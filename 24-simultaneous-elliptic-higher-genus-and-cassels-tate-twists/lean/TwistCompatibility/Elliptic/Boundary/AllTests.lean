import TwistCompatibility.Elliptic.Boundary.Constraints
import TwistCompatibility.Elliptic.Boundary.Kummer
import TwistCompatibility.Elliptic.Boundary.Planes

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open Module

theorem plane_mem (x y : ℕ) :
    triple x y ∈ planes ↔ x < 256 ∧ y < 256 ∧ planeOK x y = true := by
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    simp only [triple,List.cons.injEq] at he
    obtain ⟨rfl,rfl,_⟩ := he
    simp only [List.mem_filter,List.mem_range] at hi hj
    exact ⟨hi,hj⟩
  · rintro ⟨hx,hy,ho⟩
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr hy,ho⟩,rfl⟩⟩

theorem no_repeated_plane : planes.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_range.filter _).map (fun _ _ h => by simp [triple] at h; exact h.1)
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hn s ha hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,hh⟩ := List.mem_map.mp hb
    exact hn (List.cons.inj hh).1.symm

theorem test_count : fullTests.length = 2187 := by
  have hc (P : Profile) (h : P.length = 2176) :
      ((firstTests.map (fun t => t.map (fun s => s.erase 0))) ++ P.map (fun s => [s])).length = 2187 := by
    rw [List.length_append,List.length_map,List.length_map,h]
    decide +kernel
  exact hc planes plane_count

def isSaved (s : Codes) : Bool :=
  match s with
  | [x,y,z] => x < 256 && y < 256 && z == x ^^^ y && planeOK x y
  | _ => false

theorem representatives : selectedCanonical.all isSaved = true := by decide +kernel

theorem in_planes (s : Codes) (h : s ∈ selectedCanonical) : s ∈ planes := by
  have hv := List.all_eq_true.mp representatives _ h
  unfold isSaved at hv
  split at hv
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
    obtain ⟨⟨⟨hx,hy⟩,rfl⟩,ho⟩ := hv
    exact (plane_mem _ _).mpr ⟨hx,hy,ho⟩
  · contradiction

theorem reordered : ∀ s ∈ selected, ∃ t ∈ selectedCanonical, ∀ x ∈ s, x ∈ t := by
  decide +kernel

theorem all_implies_selected (a : Profile) (m : ℕ) (h : ∀ T ∈ fullTests, pass a m T) :
    ∀ T ∈ tests, pass a m T := by
  intro T hT
  rcases List.mem_append.mp hT with hT | hT
  · exact h T (List.mem_append.mpr (Or.inl hT))
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hT
  obtain ⟨t,ht,hst⟩ := reordered s hs
  obtain ⟨W,hw,v,hv,hm⟩ := h [t] (List.mem_append.mpr (Or.inr
    (List.mem_map.mpr ⟨t,in_planes _ ht,rfl⟩)))
  obtain rfl := List.mem_singleton.mp hv
  exact ⟨W,hw,s,by simp,fun x hx => hm x (hst x hx)⟩

def CoversRank (W : Isotropic 4) (i : Fin 112) (m : ℕ) : Prop :=
  ∀ j (hj : j < (profile i.val).length),
    finrank F ↥(W.val ⊓ localSpace (profile i.val)[j]) ≤ 1 → m.testBit j = true

theorem card_iff_rank (W : Isotropic 4) (s : Codes) (hs : closed s) :
    ((W.val : Set V) ∩ imageSet s).ncard ≤ 2 ↔ finrank F ↥(W.val ⊓ localSpace s) ≤ 1 := by
  rw [← localSpace_eq s hs]
  change ((↑(W.val ⊓ localSpace s : Submodule F V)) : Set V).ncard ≤ 2 ↔ _
  rw [number_subspace]
  exact Nat.pow_le_pow_iff_right (m := 1) (by decide : 1 < 2)

theorem covers_rank (W : Isotropic 4) (i : Fin 112) (m : ℕ) :
    covers W (profile i.val) m ↔ CoversRank W i m := by
  unfold covers CoversRank
  exact forall_congr' fun _ => forall_congr' fun hj =>
    imp_congr (card_iff_rank W _ (profile_space i _ (List.getElem_mem hj)).1) Iff.rfl

def passRank (i : Fin 112) (m : ℕ) (T : Profile) :=
  ∃ W : Isotropic 4, CoversRank W i m ∧ ∃ s ∈ T, ∀ x ∈ s, vec x ∉ W.val

theorem exact_constraint (i : Fin 112) (m : ℕ) (hm : m < 256)
    (h : ∀ T ∈ fullTests, passRank i m T) :
    validMask m ∧ (mass m = 5 → ∀ W : Isotropic 4, CoversRank W i m → vec 36 ∈ W.val) := by
  have hv : ∀ T ∈ fullTests, pass (profile i.val) m T := by
    intro T ht
    obtain ⟨W,hw,hu⟩ := h T ht
    exact ⟨W,(covers_rank W i m).mpr hw,hu⟩
  have hc := constraint i m hm (all_implies_selected _ _ hv)
  exact ⟨hc.1,fun hm W hw => hc.2 hm W ((covers_rank _ _ _).mpr hw)⟩

end TwistCompatibility.Elliptic.Boundary
