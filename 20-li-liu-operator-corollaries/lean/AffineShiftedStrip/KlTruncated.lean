import AffineShiftedStrip.KlSharpness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


namespace Truncated
noncomputable section

open Polynomial
abbrev Poly := Polynomial (ZMod 2)
abbrev R (e : ℕ) := AdjoinRoot ((X:Poly)^e)
abbrev mk (e : ℕ) := AdjoinRoot.mk ((X:Poly)^e)

instance ringFintype (e : ℕ) : Fintype (R e) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' (monic_X_pow e)).equivFun.toEquiv.symm

theorem size (e : ℕ) : Fintype.card (R e) = 2^e := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux'
    (monic_X_pow (R:=ZMod 2) e)).equivFun.toEquiv,Fintype.card_fun,
    ZMod.card,Fintype.card_fin,natDegree_X_pow]

def rep (e : ℕ) : R e → Poly := Function.surjInv AdjoinRoot.mk_surjective

theorem mkRep (e : ℕ) (x : R e) : mk e (rep e x) = x :=
  Function.surjInv_eq AdjoinRoot.mk_surjective _

def order (e : ℕ) (p : Poly) := if p = 0 then e else min e p.natTrailingDegree

theorem orderDvd (e : ℕ) (p : Poly) (i : ℕ) :
    i ≤ order e p ↔ i ≤ e ∧ X^i ∣ p := by
  by_cases h : p = 0
  · simp [order,h]
  have hi := le_rootMultiplicity_iff (n:=i) (a:=0) h
  rw [rootMultiplicity_eq_natTrailingDegree] at hi
  simpa [order,h] using and_congr_right (a:=i≤e) (fun _ => hi)

def val (e : ℕ) (x : R e) := order e (rep e x)

theorem valMk (e : ℕ) (p : Poly) : val e (mk e p) = order e p := by
  have h : X^e ∣ rep e (mk e p) - p := AdjoinRoot.mk_eq_mk.mp (mkRep e (mk e p))
  have ht (i : ℕ) : i ≤ val e (mk e p) ↔ i ≤ order e p := by
    rw [val,orderDvd,orderDvd]
    refine and_congr_right fun hi => ?_
    have hd := (pow_dvd_pow X hi).trans h
    exact ⟨fun h₁ => by simpa using dvd_sub h₁ hd,
      fun h₂ => by simpa using dvd_add hd h₂⟩
  exact le_antisymm ((ht _).mp le_rfl) ((ht _).mpr le_rfl)

theorem valZero (e : ℕ) : val e 0 = e := by
  rw [← map_zero (mk e),valMk,order,ite_eq_left rfl]

theorem valDetect (e : ℕ) (x : R e) : val e x = e ↔ x = 0 := by
  obtain ⟨p,rfl⟩ := (show Function.Surjective (mk e) from AdjoinRoot.mk_surjective) x
  rw [valMk,AdjoinRoot.mk_eq_zero,le_antisymm_iff,orderDvd]
  have : order e p ≤ e := by unfold order;split <;> omega
  simp [this]

theorem valMul (e : ℕ) (x y : R e) : val e (x*y) = min e (val e x + val e y) := by
  have hs : Function.Surjective (mk e) := AdjoinRoot.mk_surjective
  obtain ⟨p,rfl⟩ := hs x
  obtain ⟨q,rfl⟩ := hs y
  rw [← map_mul,valMk,valMk,valMk]
  by_cases hp : p=0
  · simp [hp,order]
  by_cases hq : q=0
  · simp [hq,order]
  simp only [order,ite_eq_right hp,ite_eq_right hq,ite_eq_right (mul_ne_zero hp hq),
    natTrailingDegree_mul hp hq]
  omega

theorem shiftEq (e i : ℕ) (hi : i ≤ e) (p q : Poly) :
    mk e (X^i*p) = mk e (X^i*q) ↔ mk (e-i) p = mk (e-i) q := by
  rw [AdjoinRoot.mk_eq_mk,AdjoinRoot.mk_eq_mk,← mul_sub]
  have hx : (X:Poly)^e = X^i * X^(e-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [hx]
  exact mul_dvd_mul_iff_left (pow_ne_zero i X_ne_zero)

theorem valCount (e i : ℕ) (hi : i ≤ e) :
    #{x : R e | i ≤ val e x} = 2^(e-i) := by
  rw [← size (e-i),← card_univ]
  symm
  refine card_bij (fun x _ => mk e (X^i * rep (e-i) x)) ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, by rw [valMk,orderDvd];exact ⟨hi,dvd_mul_right _ _⟩⟩
  · intro x _ y _ hx
    rwa [shiftEq e i hi,mkRep,mkRep] at hx
  · intro x hx
    have hp := ((orderDvd e (rep e x) i).mp (mem_filter.mp hx).2).2
    obtain ⟨p,hp⟩ := hp
    refine ⟨mk (e-i) p,mem_univ _,?_⟩
    exact ((shiftEq e i hi _ _).mpr (mkRep _ _)).trans
      (by rw [← hp,mkRep])

def chain (e : ℕ) : Chain (R e) where
  e := e
  q := 2
  hq := by decide
  size := size e
  v := val e
  zero := valZero e
  mul := valMul e
  count := valCount e

theorem valUnit (e : ℕ) (he : 0 < e) (x : R e) : val e x = 0 ↔ IsUnit x := by
  constructor
  · intro hx
    have hi : Function.Injective (fun y => x*y) := by
      intro y z h
      change x*y = x*z at h
      have hd : x*(y-z) = 0 := by rw [mul_sub,h,sub_self]
      rw [← valDetect,valMul,hx,zero_add] at hd
      have ht : val e (y-z) ≤ e := by unfold val order; split <;> omega
      exact sub_eq_zero.mp ((valDetect _ _).mp (by omega))
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi 1
    exact ⟨Units.mkOfMulEqOne x y hy,rfl⟩
  · rintro ⟨u,rfl⟩
    have h₁ : val e 1 = 0 := by
      rw [← map_one (mk e),valMk]
      simp [order]
    have hh := valMul e (↑u) (↑(u⁻¹))
    rw [u.mul_inv,h₁] at hh
    omega

def uniformizer (e : ℕ) (he : 0 < e) : Uniformizer (chain e) where
  π := mk e X
  val := by
    change val e (mk e X) = 1
    rw [valMk,order,ite_eq_right X_ne_zero,natTrailingDegree_X,min_eq_right he]
  detects := valDetect e
  unit := valUnit e he

def bit (e : ℕ) (x : R e) := (rep e x).coeff (e-1)

theorem bitMk (e : ℕ) (he : 0 < e) (p : Poly) :
    bit e (mk e p) = p.coeff (e-1) := by
  have h : X^e ∣ rep e (mk e p) - p := AdjoinRoot.mk_eq_mk.mp (mkRep e (mk e p))
  have hf := X_pow_dvd_iff.mp h (e-1) (by omega)
  rwa [coeff_sub,sub_eq_zero] at hf

def parity (x : ZMod 2) : ℂ := if x=0 then 1 else -1

theorem parityAdd (x y : ZMod 2) : parity (x+y) = parity x * parity y := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;>
    simp [parity,CharTwo.add_self_eq_zero]

def character (e : ℕ) (he : 0 < e) : AddChar (R e) ℂ where
  toFun := fun x => parity (bit e x)
  map_zero_eq_one' := by rw [← map_zero (mk e),bitMk e he,coeff_zero];rfl
  map_add_eq_mul' := by
    intro x y
    have hs : Function.Surjective (mk e) := AdjoinRoot.mk_surjective
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    rw [← map_add,bitMk e he,coeff_add,bitMk e he,bitMk e he,parityAdd]

theorem primitive (e : ℕ) (he : 0 < e) : (character e he).IsPrimitive := by
  intro x hx h
  obtain ⟨p,rfl⟩ := (show Function.Surjective (mk e) from AdjoinRoot.mk_surjective) x
  have hd : ¬X^e ∣ p := mt AdjoinRoot.mk_eq_zero.mpr hx
  rw [X_pow_dvd_iff] at hd
  push Not at hd
  obtain ⟨i,hi,hp⟩ := hd
  let n := e-1-i
  have hh := DFunLike.congr_fun h (mk e (X^n))
  change parity (bit e (mk e p * mk e (X^n))) = 1 at hh
  rw [← map_mul,bitMk e he,coeff_mul_X_pow',ite_eq_left (by unfold n;omega),
    show e-1-n=i by unfold n;omega,parity,ite_eq_right hp] at hh
  norm_num at hh

theorem killsSquares (m : ℕ) (he : 0 < 6*m) (x : R (6*m)) :
    character (6*m) he (x^2) = 1 := by
  obtain ⟨p,rfl⟩ := (show Function.Surjective (mk (6*m)) from AdjoinRoot.mk_surjective) x
  change parity (bit (6*m) (mk (6*m) p ^ 2)) = 1
  rw [← map_pow, bitMk _ he,← map_frobenius_expand 2,coeff_map,
    coeff_expand (by decide : 0 < 2),ite_eq_right (by omega),map_zero]
  rfl

open scoped Classical in
/-- Exact Kloosterman sum in F₂[T]/(T^(6m)), with no external assumptions. -/
theorem sharpPolynomial (m : ℕ) (hm : 0 < m) :
    kl (character (6*m) (by omega)) 1 1 = (2:ℂ)^(4*m) := by
  have he : 0 < 6*m := by omega
  let : Nontrivial (R (6*m)) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [size]
    exact one_lt_pow₀ (by decide) he.ne'
  let : CharP (R (6*m)) 2 := CharP.of_ringHom_of_ne_zero (mk (6*m)) 2 (by decide)
  exact sharp (uniformizer _ he) _ (primitive _ he) (killsSquares m he) m rfl rfl

end
end Truncated
end AffineShiftedStrip.Kloosterman
