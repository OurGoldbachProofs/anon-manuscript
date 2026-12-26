import Char2Symplectic.LeafSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network.Leaf
open Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (J : LinearMap.BilinForm K V)
  (hj : J.Nondegenerate) (hd : Module.finrank K V = 4)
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
    (ho : J v u = 0) {L : Module.End K V} {e : K} (he : ∀ x y, J x (L y) = J (L x) y + e * J x y)
    (h₁ : J v (L v) = 0) (h₂ : J u (L v) = 0) (h₃ : J u (L u) = 0)
    (x : V) (hx : x ∈ span K ({u,v} : Set V)) :
    L x ∈ span K ({u,v} : Set V) := by
  have h₄ : J v (L u) = 0 := by rw [he,hs (L v),h₂,ho,mul_zero,zero_add]
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hx
  rw [map_add,map_smul,map_smul]
  exact add_mem (smul_mem _ _ (planeMember J hj hd hs ha hv hu ho _ h₄ h₃))
    (smul_mem _ _ (planeMember J hj hd hs ha hv hu ho _ h₁ h₂))

include hj hd hs ha in
theorem lineDependence {v a b : V} (hv : v ≠ 0)
    (va : J v a = 0) (vb : J v b = 0) (ab : J a b = 0) :
    ∃ x y t : K, (x ≠ 0 ∨ y ≠ 0) ∧ x • a + y • b + t • v = 0 := by
  by_cases he : ∃ r : K, r • v = a
  · obtain ⟨r,rfl⟩ := he
    exact ⟨1,0,-r,.inl one_ne_zero,by simp⟩
  push Not at he
  obtain ⟨r,s,h⟩ := mem_span_pair.mp (planeMember J hj hd hs ha hv he va b vb ab)
  refine ⟨r,-1,s,.inr (neg_ne_zero.mpr one_ne_zero),?_⟩
  rw [← h,neg_smul,one_smul]
  abel

include hj hd hs ha in
theorem movingLine {v a b : V} (hv : v ≠ 0)
    (va : J v a = 0) (vb : J v b = 0) (ab : J a b = 0)
    (P Q : V →ₗ[K] K) (p q r s : Series K)
    (hP : P a = term 0 0 p) (hQ : Q b = term 0 0 q)
    (hp : P b = term 0 1 (s + shift 1 0 p))
    (hq : Q a = term 1 0 (s + shift 0 1 q))
    (pv : P v = term 0 0 s) (qv : Q v = term 0 0 s) :
    cleared (s + shift 1 0 p) (s + shift 0 1 q)
      ((s + shift 1 0 p) * (s + shift 0 1 q) -
       (s + shift 1 0 p + shift 0 1 q + shift 1 1 r) * s) ≠ 0 := by
  obtain ⟨x,y,t,ne,he⟩ := lineDependence J hj hd hs ha hv va vb ab
  apply lineNonzero p q r s x y (P b) (Q a) t ne hp hq
  · have eq := congrArg P he
    simpa only [map_zero,map_add,map_smul,smul_eq_mul,hP,pv] using eq
  have eq := congrArg Q he
  simpa only [map_zero,map_add,map_smul,smul_eq_mul,hQ,qv] using eq

end Char2Symplectic.Network.Leaf
