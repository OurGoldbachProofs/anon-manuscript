import TuzaTriangleTransversal.TttPacking
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

theorem finite_game {I J : Type} [Fintype J] (S : Finset I) (A : I → J → ℝ)
    (h : ∀ g : J → ℝ, (∀ j, 0 ≤ g j) → ∃ i ∈ S, 0 ≤ ∑ j, A i j * g j) :
    ∃ w : I → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i) = 1 ∧
      ∀ j, 0 ≤ ∑ i ∈ S, w i * A i j := by
  classical
  let v : ↥S → J → ℝ := fun i => A i
  have hmeet : ¬ Disjoint (convexHull ℝ (Set.range v)) (Set.Ici (0 : J → ℝ)) := by
    intro hd
    obtain ⟨f,u,z,hf,huz,hz⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((Set.finite_range v).isCompact_convexHull ℝ)
      (convex_Ici _) isClosed_Ici hd
    have hz' := hz 0 (Set.mem_Ici.mpr le_rfl)
    rw [map_zero] at hz'
    let b := fun j : J => fun k : J => if j = k then (1 : ℝ) else 0
    have hn : ∀ j, 0 ≤ f (b j) := by
      intro j
      by_contra! hn
      have hp : 0 ≤ z / f (b j) := (div_pos_of_neg_of_neg hz' hn).le
      have hm : (z / f (b j)) • b j ∈ Set.Ici (0 : J → ℝ) := by
        intro k
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul,b]
        split
        · rw [mul_one]; exact hp
        · rw [mul_zero]
      have hbad := hz _ hm
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hbad
      exact (lt_irrefl _ hbad)
    obtain ⟨i,hi,he⟩ := h (fun j => f (b j)) hn
    have hx : f (A i) < u := hf _ (subset_convexHull ℝ _ ⟨⟨i,hi⟩,rfl⟩)
    have hu : A i = ∑ j, A i j • b j := pi_eq_sum_univ _
    rw [hu,map_sum] at hx
    simp only [map_smul,smul_eq_mul] at hx
    linarith
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp hmeet
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s,w,hw,hw',hx⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'] at hx
  let W := fun i : ↥S => if i ∈ s then w i else 0
  refine ⟨fun i => if hi : i ∈ S then W ⟨i,hi⟩ else 0,?_,?_,?_⟩
  · intro i hi
    simp only [hi,↓reduceDIte,W]
    split
    · exact hw _ ‹_›
    · exact le_rfl
  · rw [Finset.sum_dite_of_true (fun i hi => hi)]
    unfold W
    rw [Finset.sum_ite_mem,Finset.univ_inter,hw']
  · intro j
    have he : 0 ≤ x j := hy j
    rw [← hx,Finset.sum_apply] at he
    rw [Finset.sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
    have heq : ∀ i : ↥S, (if hi : i.val ∈ S then W ⟨i.val,hi⟩ else 0) = W i :=
      fun i => by rw [dite_eq_left i.property]
    simp only [heq,W,ite_mul,zero_mul]
    rw [Finset.sum_ite_mem _ s (fun i => w i * A i j),Finset.univ_inter]
    exact he

end TuzaTriangleTransversal
