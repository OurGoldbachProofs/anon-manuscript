import Char2Symplectic.DirectedFlag

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Submodule
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (J : LinearMap.BilinForm K V) (hj : J.Nondegenerate) (hd : Module.finrank K V = 4)
  (hs : ∀ x y, J x y = J y x) (ha : ∀ x, J x x = 0)

include hj hd hs ha in
theorem planeMember {v u : V} (hv : v ≠ 0) (hu : ∀ a : K, a • v ≠ u)
    (ho : J v u = 0) (z : V) (h₁ : J v z = 0) (h₂ : J u z = 0) :
    z ∈ span K ({u,v} : Set V) := by
  let P := span K ({u,v} : Set V)
  have hli : LinearIndependent K ![u,v] := linearIndependent_fin2.mpr ⟨hv,hu⟩
  have dim : Module.finrank K P = 2 := by
    have he := finrank_span_eq_card hli
    rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at he
    exact he
  have aux (x : V) (hx : J v x = 0) (hy : J u x = 0) : x ∈ J.orthogonal P := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y h
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp h
    simp [hx,hy]
  have sub : P ≤ J.orthogonal P := by
    refine span_le.mpr ?_
    intro x hx
    rcases hx with hx|hx
    · rw [hx]
      exact aux u ho (ha u)
    · have equ : x = v := hx
      rw [equ]
      exact aux v (ha v) ((hs u v).trans ho)
  have eq : P = J.orthogonal P := eq_of_le_of_finrank_le sub
    (by rw [J.finrank_orthogonal hj,hd,dim])
  change z ∈ P
  rw [eq]
  exact aux _ h₁ h₂

include hj hd hs ha in
theorem stablePair {v u : V} (hv : v ≠ 0) (hu : ∀ a : K, a • v ≠ u)
    (ho : J v u = 0) {L : Module.End K V} {e : K} (he : conformal J L e)
    (h₁ : J v (L v) = 0) (h₂ : J u (L v) = 0) (h₃ : J u (L u) = 0)
    (x : V) (hx : x ∈ span K ({u,v} : Set V)) :
    L x ∈ span K ({u,v} : Set V) := by
  have h₄ : J v (L u) = 0 := by rw [he,hs (L v),h₂,ho,mul_zero,zero_add]
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hx
  rw [map_add,map_smul,map_smul]
  exact add_mem (smul_mem _ _ (planeMember J hj hd hs ha hv hu ho _ h₄ h₃))
    (smul_mem _ _ (planeMember J hj hd hs ha hv hu ho _ h₁ h₂))

variable [Fintype ι] [Fintype K]

include hj hd hs ha in
theorem quarticFlag (W : ι → ι → K) (L : ι → Module.End K V) (v : ι → V)
    (e : ι → K) (he : ∀ i, conformal J (L i) (e i)) (hn : ∀ i, v i ≠ 0)
    (ho : ∀ i j, J (v i) (v j) = 0)
    (h₁ : ∀ i j, J (v i) (L j (v i)) = 0) (h₂ : ∀ i j, J (v i) (L j (v j)) = 0)
    (hc : ∀ i, (∀ j, ∃ c : K, c • v i = v j) → ∀ a b,
      J (L a (v i)) (L b (v i)) = 0 ∧ J (L a (v i)) (L b (L a (v i))) = 0)
    (hk : Module.finrank K (ι → V) < Fintype.card K) :
    ∃ t : K, ∀ a : K, Function.Injective
      (background W L + t • (LinearMap.id : Module.End K (ι → V)) + a • tails J v :
        Module.End K (ι → V)) := by
  classical
  by_cases hcol : ∃ i, ∀ j, ∃ c : K, c • v i = v j
  · obtain ⟨i,hc'⟩ := hcol
    by_cases hin : ∀ j, ∃ c : K, c • v i = L j (v i)
    · apply commonFlag W L J v (span K {v i}) _ _ _ hk
      · exact fun j => mem_span_singleton.mpr (hc' j)
      · intro j x hx
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
        simp [ho]
      · intro j x hx
        obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
        rw [map_smul]
        exact smul_mem _ _ (mem_span_singleton.mpr (hin j))
    push Not at hin
    obtain ⟨a,ha'⟩ := hin
    apply commonFlag W L J v (span K {L a (v i),v i}) _ _ _ hk
    · intro j
      obtain ⟨c,heq⟩ := hc' j
      rw [← heq]
      exact smul_mem _ _ (subset_span (by simp))
    · intro j x hx
      obtain ⟨c,heq⟩ := hc' j
      obtain ⟨b,d,rfl⟩ := mem_span_pair.mp hx
      rw [← heq]
      simp [h₁,ha]
    · exact fun j => stablePair J hj hd hs ha (hn i) ha' (h₁ i a) (he j)
        (h₁ i j) (hc i hc' a j).1 (hc i hc' a j).2
  push Not at hcol
  let U := span K (Set.range v)
  apply commonFlag W L J v U _ _ _ hk
  · exact fun i => subset_span (Set.mem_range_self i)
  · intro i x hx
    have h : U ≤ LinearMap.ker (J (v i)) := span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact ho i j)
    exact h hx
  · intro j x hx
    obtain ⟨i,hij⟩ := hcol j
    have hp := planeMember J hj hd hs ha (hn j) hij (ho j i)
    have small : U ≤ span K ({v i,v j} : Set V) := span_le.mpr (by
      rintro _ ⟨a,rfl⟩
      exact hp _ (ho j a) (ho i a))
    have large : span K ({v i,v j} : Set V) ≤ U := by
      apply span_mono
      simp [Set.insert_subset_iff]
    exact large (stablePair J hj hd hs ha (hn j) hij (ho j i) (he j)
      (h₁ j j) (h₂ i j) (h₁ i j) x (small hx))

end Char2Symplectic.Network
