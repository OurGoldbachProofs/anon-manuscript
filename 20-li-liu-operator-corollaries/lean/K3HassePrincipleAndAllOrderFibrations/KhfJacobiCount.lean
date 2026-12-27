import K3HassePrincipleAndAllOrderFibrations.KhfCubeCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Selmer
open Eisen
variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

/-- Affine chart counts by t and the remaining points at infinity. -/
def points (r s : ZMod p) : ℕ :=
  (∑ t, cubes (r*t)*cubes (s*(1-t))) + cubes (s*r⁻¹)

theorem minus (k : χ^3=1) : χ (-1) = 1 := by
  have e := third k (neg_ne_zero.mpr one_ne_zero)
  have q : χ (-1)^2=1 := by rw [← map_pow,neg_sq,one_pow,map_one]
  rwa [pow_succ,q,one_mul] at e

theorem reflect (h : χ ≠ 1) : ∑ t, χ (1-t) = 0 :=
  ((Equiv.subLeft 1).sum_comp χ).trans (MulChar.sum_eq_zero_of_ne_one h)

set_option maxHeartbeats 1200000 in
theorem jacobiCount (hp : p%3=1) (h : χ ≠ 1) (k : χ^3=1) (r s : ZMod p) :
    (points r s:E) = p+1+χ r*χ s*jacobiSum χ χ+star (χ r*χ s*jacobiSum χ χ) := by
  have l : χ⁻¹ ≠ 1 := inv_ne_one.mpr h
  have a : χ (r⁻¹) = χ⁻¹ r := by rw [MulChar.inv_apply,Ring.inverse_eq_inv]
  have b : χ⁻¹ (r⁻¹) = χ r := by rw [MulChar.inv_apply,Ring.inverse_eq_inv,inv_inv]
  have g : jacobiSum χ⁻¹ χ = -1 := by rw [jacobiSum_comm,jacobiSum_nontrivial_inv h,minus k]
  have j : jacobiSum χ χ⁻¹ = -1 := by rw [jacobiSum_comm,g]
  have expand (t : ZMod p) :
      (cubes (r*t):E)*cubes (s*(1-t)) =
      1+χ r*χ t+χ⁻¹ r*χ⁻¹ t+χ s*χ (1-t)+χ⁻¹ s*χ⁻¹ (1-t)+
      (χ r*χ s)*(χ t*χ (1-t))+(χ r*χ⁻¹ s)*(χ t*χ⁻¹ (1-t))+
      (χ⁻¹ r*χ s)*(χ⁻¹ t*χ (1-t))+(χ⁻¹ r*χ⁻¹ s)*(χ⁻¹ t*χ⁻¹ (1-t)) := by
    simp only [cubeWeight hp h k,map_mul]
    ring
  unfold points
  rw [Nat.cast_add,Nat.cast_sum,cubeWeight hp h k,map_mul,map_mul,a,b]
  simp only [Nat.cast_mul,expand,Finset.sum_add_distrib,← Finset.mul_sum,reflect h,reflect l,
    MulChar.sum_eq_zero_of_ne_one h,MulChar.sum_eq_zero_of_ne_one l,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul,star_mul,starJacobi k,starCubic k]
  unfold jacobiSum at j g ⊢
  rw [j,g]
  ring

theorem weightedNorm (h : χ ≠ 1) (k : χ^3=1) {r s : ZMod p} (hr : r ≠ 0) (hs : s ≠ 0) :
    (χ r*χ s*jacobiSum χ χ).norm = (p:ℤ) := by
  have unit {t : ZMod p} (ht : t ≠ 0) : (χ t).norm=1 := by
    apply Int.cast_injective (α:=E)
    rw [norm_star_mul,starCubic k,← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ht),Int.cast_one]
  rw [map_mul,map_mul,unit hr,unit hs,normJacobi h k,one_mul,one_mul]

theorem hasseBound (hp : p%3=1) {r s : ZMod p} (hr : r ≠ 0) (hs : s ≠ 0) :
    ((points r s:ℤ)-p-1)^2 ≤ 4*p := by
  obtain ⟨χ,h,k⟩ := existsCubic p hp
  let z := χ r*χ s*jacobiSum χ χ
  have e : (points r s:E) = p+1+z+star z := jacobiCount hp h k r s
  have tr : (points r s:ℤ) = p+1+z.re+(z.re+-1*z.im) := by
    simpa [show (1:E).re = 1 from rfl] using congrArg QuadraticAlgebra.re e
  have nm : z.norm = (p:ℤ) := weightedNorm h k hr hs
  rw [norm_eq] at nm
  rw [tr]
  nlinarith only [nm,sq_nonneg z.im]

theorem positiveCount (hp : p%3=1) {r s : ZMod p} (hr : r ≠ 0) (hs : s ≠ 0) :
    0 < points r s := by
  have h := hasseBound hp hr hs
  by_contra! v
  rw [Nat.eq_zero_of_le_zero v,Nat.cast_zero] at h
  have n : (2:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  nlinarith
theorem cubeWitness {t : ZMod p} (h : cubes t ≠ 0) : ∃ u, u^3=t := by
  obtain ⟨u,e⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨u,(Finset.mem_filter.mp e).2⟩

theorem diagonal (hp : p%3=1) {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    (∃ u v : ZMod p, a+b*u^3+c*v^3=0) ∨ (∃ v : ZMod p, b+c*v^3=0) := by
  let r := a/b
  let s := a/c
  have pos := positiveCount hp (show r ≠ 0 from div_ne_zero ha hb)
    (show s ≠ 0 from div_ne_zero ha hc)
  by_cases hv : cubes (s*r⁻¹)=0
  · rw [points,hv,add_zero] at pos
    obtain ⟨t,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
    obtain ⟨u,hu⟩ := cubeWitness (left_ne_zero_of_mul n)
    obtain ⟨v,hw⟩ := cubeWitness (right_ne_zero_of_mul n)
    left
    refine ⟨-u,-v,?_⟩
    rw [show (-u)^3 = -(u^3) by ring,show (-v)^3 = -(v^3) by ring,hu,hw]
    unfold r s
    field_simp
    ring
  obtain ⟨v,e⟩ := cubeWitness hv
  right
  refine ⟨-v,?_⟩
  rw [show (-v)^3 = -(v^3) by ring,e]
  unfold r s
  field_simp
  ring

end Selmer

end K3HassePrincipleAndAllOrderFibrations
