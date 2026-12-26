import TwistCompatibility.Genus2.Local.OrbitCertificate

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

theorem J_address : form 366 = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem form_add {x y : ℕ} (hx : x < 1024) (hy : y < 1024) :
    form (x ^^^ y) = form x + form y := by
  have hb : x ^^^ y < 1024 := Nat.xor_lt_two_pow (n := 10) hx hy
  rw [show form (x ^^^ y) = decodeMatrix ⟨_,hb⟩ from as_rows ⟨_,hb⟩,
    show form x = decodeMatrix ⟨_,hx⟩ from as_rows ⟨_,hx⟩,
    show form y = decodeMatrix ⟨_,hy⟩ from as_rows ⟨_,hy⟩]
  ext i j
  exact congrFun (bits_xor 10 x y) (slot i j)

theorem rows_lt {x : ℕ} (hx : x < 1024) : ∀ u ∈ background x, u < 2^4 :=
  bounded_spec.mp (List.all_eq_true.mp words_ok.2.1 (background x)
    (List.mem_map_of_mem (List.mem_range.mpr hx)))

theorem rank_form {x : ℕ} (hx : x < 1024) :
    (form x).rank = Curves.rank (background x) :=
  (Curves.rank_eq 4 _ (rows_lt hx)).symm

def profile (x : ℕ) : ℕ × ℕ × Bool :=
  (Curves.rank (background x),Curves.rank (background (x ^^^ 366)),
    decide (∀ i, form x i i = 0))

theorem profile_eq {x : ℕ} (hx : x < 1024) : signature (form x) = profile x := by
  have hb : x ^^^ 366 < 1024 := Nat.xor_lt_two_pow (n := 10) hx (by decide)
  unfold signature profile
  rw [← J_address,← form_add hx (by decide),rank_form hx,rank_form hb]

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem signatures_distinct : (reps.map profile).Nodup := by decide +kernel

theorem distinct {r s : ℕ} (hr : r ∈ reps) (hs : s ∈ reps)
    (h : signature (form r) = signature (form s)) : r = s := by
  rw [profile_eq (reps_bounded _ hr),profile_eq (reps_bounded _ hs)] at h
  have hn := List.Nodup.of_map _ signatures_distinct
  exact (List.nodup_map_iff_inj_on hn).mp signatures_distinct _ hr _ hs h

theorem separate {r s : ℕ} (hr : r ∈ reps) (hs : s ∈ reps)
    (h : Congruent (form r) (form s)) : r = s :=
  distinct hr hs (h.invariant (form_symm _ (reps_bounded _ hr)))

theorem tagged {t : ℕ} (ht : t ∈ tape) :
    label t ∈ reps ∧ Congruent (form (label t)) (form (address t)) := by
  have hm : address t ∈ tape.map address := List.mem_map_of_mem ht
  rw [complete_tape] at hm
  exact valid_sound (List.all_eq_true.mp correct_tape _ ht) (List.mem_range.mp hm)

/-- The full symmetric space splits into sixteen disjoint symplectic congruence classes. -/
theorem classification (A : Mat) (hs : A.IsSymm) :
    ∃! r, r ∈ reps ∧ Congruent (form r) A := by
  have hm := (mem_space A).mpr hs
  rw [space,←complete_tape,List.map_map] at hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hr,he⟩ := tagged ht
  exact ⟨label t,⟨hr,he⟩,fun _ k => separate k.1 hr (k.2.trans he.symm)⟩

theorem signature_iff {A B : Mat} (ha : A.IsSymm) (hb : B.IsSymm) :
    Congruent A B ↔ signature A = signature B := by
  refine ⟨fun h => h.invariant ha,fun h => ?_⟩
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := classification A ha
  obtain ⟨s,⟨hs,hs'⟩,_⟩ := classification B hb
  have he := distinct hr hs ((hr'.symm.invariant ha).symm.trans
    (h.trans (hs'.symm.invariant hb)))
  subst s
  exact hr'.symm.trans hs'

theorem count_as_card (f : Mat → Bool) :
    space.countP f = {A : Mat | A.IsSymm ∧ f A = true}.ncard := by
  classical
  have he : {A : Mat | A.IsSymm ∧ f A = true} =
      (↑(space.filter f).toFinset : Set Mat) := by
    ext A
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,mem_space]
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup (space_nodup.filter f),
    List.countP_eq_length_filter]

def orbitSize (A : Mat) := {B : Mat | Congruent A B}.ncard

theorem size_eq {r : ℕ} (hr : r ∈ reps) : orbitSize (form r) = (tape.map label).count r := by
  classical
  let f : Mat → Bool := fun B => decide (Congruent (form r) B)
  have he : {B : Mat | Congruent (form r) B} =
      {B : Mat | B.IsSymm ∧ f B = true} := by
    ext B
    simp only [Set.mem_ofPred_eq,f,decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨?_,h⟩
      obtain ⟨P,_,rfl⟩ := h
      exact pull_symm P (form_symm _ (reps_bounded _ hr))
    · exact And.right
  rw [orbitSize,he,←count_as_card,space,←complete_tape,List.countP_map,List.countP_map,
    List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro t ht
  obtain ⟨hr',h'⟩ := tagged ht
  simp only [Function.comp_apply,f,decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h => separate hr' hr (h'.trans h.symm),fun eq => eq ▸ h'⟩

theorem orbit_sizes : reps.map (fun r => orbitSize (form r)) =
    [1,15,20,60,15,45,180,180,15,180,12,180,60,45,1,15] := by
  rw [List.map_congr_left (g := fun r => (tape.map label).count r) (fun _ h => size_eq h)]
  exact frequencies

theorem sum_orbits : (reps.map (fun r => orbitSize (form r))).sum = 1024 := by
  rw [orbit_sizes]
  exact partition_size


end TwistCompatibility.Genus2.Local.Orbit
