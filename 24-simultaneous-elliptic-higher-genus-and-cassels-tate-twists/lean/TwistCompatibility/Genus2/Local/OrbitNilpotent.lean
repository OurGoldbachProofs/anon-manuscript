import TwistCompatibility.Genus2.Local.OrbitPartition

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

def nilReps : List ℕ := [0,1,6,7]

def nilTest (x : ℕ) : Bool :=
  decide (cols (prod (prod (fromCode x) wJ) (fromCode x)) = 0)

theorem nil_test_spec {r : ℕ} (hr : r ∈ reps) :
    nilTest r = true ↔ form r * J * form r = 0 := by
  simp only [nilTest,decide_eq_true_eq,cols_prod,cols_form _ (reps_bounded _ hr),cols_J]

set_option maxHeartbeats 2000000

theorem nil_filter : reps.filter nilTest = nilReps := by decide +kernel

theorem nil_mem {r : ℕ} :
    r ∈ nilReps ↔ r ∈ reps ∧ form r * J * form r = 0 := by
  rw [←nil_filter,List.mem_filter]
  exact and_congr_right fun hr => nil_test_spec hr

theorem J_cancel (A : Mat) : J * (J * A) = A := by rw [←mul_assoc,J_sq,one_mul]

theorem square_zero_iff (N : Mat) : N ^ 2 = 0 ↔ J * N * J * (J * N) = 0 := by
  rw [sq,mul_assoc,J_cancel,mul_assoc]
  constructor
  · intro h
    rw [h,mul_zero]
  · intro h
    rw [←J_cancel (N*N),h,mul_zero]

/-- The three nonzero classes have symmetric parts at addresses 1, 6 and 7. -/
theorem classify_nil {N : Mat} (hs : (J * N).IsSymm) (hn : N ^ 2 = 0) :
    ∃! r, r ∈ nilReps ∧ Congruent (form r) (J * N) := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := classification _ hs
  exact ⟨r,⟨nil_mem.mpr ⟨hr,he.sandwich_iff.mpr ((square_zero_iff N).mp hn)⟩,he⟩,
    fun s k => hu s ⟨(nil_mem.mp k.1).1,k.2⟩⟩

theorem form_zero : form 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem classify_nonzero {N : Mat} (hs : (J * N).IsSymm) (hn : N ^ 2 = 0) (hz : N ≠ 0) :
    ∃! r, r ∈ [1,6,7] ∧ Congruent (form r) (J * N) := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := classify_nil hs hn
  refine ⟨r,⟨?_,he⟩,fun s k => hu s ⟨List.mem_cons_of_mem _ k.1,k.2⟩⟩
  rcases List.mem_cons.mp hr with h|h
  · subst r
    obtain ⟨P,_,hp⟩ := he
    rw [form_zero,pull,mul_zero,zero_mul] at hp
    exact (hz (by rw [←J_cancel N,←hp,mul_zero])).elim
  · exact h

theorem nil_orbit_sizes : nilReps.map (fun r => orbitSize (form r)) = [1,15,15,45] := by
  rw [List.map_congr_left (g := fun r => (tape.map label).count r)
    (fun _ h => size_eq (nil_mem.mp h).1)]
  have he := frequencies
  simp only [reps,List.map_cons,List.map_nil,sizes,List.cons.injEq] at he
  exact congrArg₂ List.cons he.1 (congrArg₂ List.cons he.2.1
    (congrArg₂ List.cons he.2.2.2.2.1 (congrArg₂ List.cons he.2.2.2.2.2.1 rfl)))

/-- Congruence of JN is conjugacy of the operators N. -/
theorem conjugacy {N T : Mat} :
    Congruent (J * N) (J * T) ↔ ∃ P, Sp P ∧ N * P = P * T := by
  have h (P : Mat) (hP : Sp P) : pull P (J * N) = J * T ↔ N * P = P * T := by
    have he : Pᵀ * J * P = J := hP
    constructor
    · intro hk
      have hp : J * (Pᵀ * J) * P = 1 := by rw [mul_assoc,he,J_sq]
      have hi : P * J * (Pᵀ * J) = 1 := by rw [mul_assoc,mul_eq_one_comm.mp hp]
      calc
        _ = (P * J * (Pᵀ * J)) * (N * P) := by rw [hi,one_mul]
        _ = P * (J * pull P (J * N)) := by simp only [pull,mul_assoc]
        _ = _ := by rw [hk,J_cancel]
    · intro hk
      calc
        _ = Pᵀ * J * (N * P) := by simp only [pull,mul_assoc]
        _ = _ := by rw [hk,←mul_assoc,he]
  exact exists_congr fun P => and_congr_right fun hP => h P hP

theorem delta_conjugacy {N T : Mat} :
    Congruent (J * N) (J * T) ↔ ∃ P, Sp P ∧ (1 + N) * P = P * (1 + T) := by
  rw [conjugacy]
  simp only [add_mul,mul_add,one_mul,mul_one,add_right_inj]

/-- The additional alternating rank-two model is encoded by columns of Δ. -/
def missing : List ℕ := [7,12,10,8]

def part (d : List ℕ) : Mat := J * (1 + operator d)

theorem part_addresses :
    part identity = form 0 ∧ part alternating = form 1023 ∧
    part onePair = form 19 ∧ part twoPairs = form 915 ∧ part missing = form 6 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    ext i j
    simp only [part,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero]
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem same_profile {x y : ℕ} (hx : x < 1024) (hy : y < 1024)
    (he : profile x = profile y) : Congruent (form x) (form y) := by
  rw [signature_iff (form_symm _ hx) (form_symm _ hy),profile_eq hx,profile_eq hy,he]

theorem model_classes :
    Congruent (form 0) (part identity) ∧ Congruent (form 1) (part alternating) ∧
    Congruent (form 1) (part onePair) ∧ Congruent (form 7) (part twoPairs) ∧
    Congruent (form 6) (part missing) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := part_addresses
  rw [h₀,h₁,h₂,h₃,h₄]
  exact ⟨.refl _,same_profile (by decide) (by decide) (by decide +kernel),
    same_profile (by decide) (by decide) (by decide +kernel),
    same_profile (by decide) (by decide) (by decide +kernel),.refl _⟩

theorem duplicate : Congruent (part alternating) (part onePair) :=
  model_classes.2.1.symm.trans model_classes.2.2.1

theorem missing_valid : (part missing).IsSymm ∧ (1 + operator missing)^2 = 0 := by
  have he := part_addresses.2.2.2.2
  refine ⟨he.symm ▸ form_symm 6 (by decide), (square_zero_iff _).mpr ?_⟩
  change part missing * J * part missing = 0
  rw [he]
  exact (nil_mem.mp (show 6 ∈ nilReps by decide)).2

theorem missing_new (d : List ℕ) (hd : d ∈ deltas) : ¬ Congruent (part missing) (part d) := by
  intro h
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := model_classes
  simp only [deltas,List.mem_cons,List.not_mem_nil,or_false] at hd
  have ht := h₄.trans h
  rcases hd with rfl | rfl | rfl | rfl
  · exact absurd (separate (by decide) (by decide) (ht.trans h₀.symm)) (by decide)
  · exact absurd (separate (by decide) (by decide) (ht.trans h₁.symm)) (by decide)
  · exact absurd (separate (by decide) (by decide) (ht.trans h₂.symm)) (by decide)
  · exact absurd (separate (by decide) (by decide) (ht.trans h₃.symm)) (by decide)


end TwistCompatibility.Genus2.Local.Orbit
