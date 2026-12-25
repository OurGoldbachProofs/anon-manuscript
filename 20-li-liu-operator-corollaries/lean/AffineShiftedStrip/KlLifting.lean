import AffineShiftedStrip.Kloosterman
import AffineShiftedStrip.KlCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


noncomputable section

variable {R : Type} [CommRing R] [Fintype R]

/-- A generator of the maximal ideal, with the top valuation detecting zero. -/
structure Uniformizer (C : Chain R) where
  π : R
  val : C.v π = 1
  detects : ∀ x, C.v x = C.e ↔ x = 0
  unit : ∀ x, C.v x = 0 ↔ IsUnit x

variable {C : Chain R} (P : Uniformizer C)
include P in
theorem uniformizerPower (n : ℕ) : C.v (P.π ^ n) = min C.e n := by
  induction n with
  | zero => simp [(P.unit _).mpr isUnit_one]
  | succ n ih => rw [pow_succ,C.mul,ih,P.val]; omega

theorem liftExponents (e k j : ℕ) (hk : k = (e+2)/3) (hj : j < k)
    (h : k+2*j < e) :
    k + (e-1-k-2*j) + 2*j = e-1 ∧ e ≤ 2*(k+(e-1-k-2*j))+j := by omega

/-- Linear and quadratic Taylor phases, indexed by the inverse of the base unit. -/
def phase (a b x d : R) := (a-b*x^2)*d+b*x^3*d^2

def survives (P : Uniformizer C) (ψ : AddChar R ℂ) (a b x : R) (k : ℕ) : Prop :=
  ∀ y : R, ψ (phase a b x (P.π^k*y)) = 1

theorem linearLastLayer (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b x : R)
    (k : ℕ) (hk : k < C.e) (he : 2 ≤ C.e) (hs : survives P ψ a b x k) :
    0 < C.v (a-b*x^2) := by
  by_contra! h
  let t := P.π^(C.e-1)
  have ht : C.v t = C.e-1 := by unfold t; rw [uniformizerPower]; omega
  have hz : t^2 = 0 := (P.detects _).mp (by rw [sq,C.mul,ht]; omega)
  have hne : t*(a-b*x^2) ≠ 0 := by
    rw [ne_eq,← P.detects,C.mul,ht]; omega
  apply hψ hne
  ext y
  have H := hs (P.π^(C.e-1-k)*y)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : k ≤ C.e-1),phase,
      mul_pow,hz,zero_mul,mul_zero,add_zero] at H
  change ψ (t*(a-b*x^2)*y) = 1
  rwa [mul_right_comm,mul_comm (t*y)]

variable [CharP R 2]

theorem classCongruence (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (a b x y : R) (hb : C.v b = 0) (k : ℕ) (hk : k = (C.e+2)/3)
    (hx : survives P ψ a b x k) (hy : survives P ψ a b y k) :
    (C.e-k+1)/2 ≤ C.v (x-y) := by
  by_contra! h
  let j := C.v (x-y)
  have hj : j < k := by unfold j; omega
  have hl : k + 2*j < C.e := by unfold j; omega
  obtain ⟨hlin,hquad⟩ := liftExponents C.e k j hk hj hl
  let m := C.e-1-k-2*j
  let t := P.π^(k+m)
  have ht : C.v t = k+m := by unfold t; rw [uniformizerPower]; unfold m; omega
  have hne : b*(x-y)^2*t ≠ 0 := by
    rw [ne_eq,← P.detects,C.mul,C.mul,hb,sq,C.mul,ht]
    change min C.e (min C.e (0+min C.e (j+j)) + (k+m)) ≠ C.e
    unfold m
    omega
  have hz (w : R) : b*(x^3-y^3)*(t*w)^2 = 0 := by
    have hd : x^3-y^3 = (x-y)*(x^2+x*y+y^2) := by ring
    rw [← P.detects,hd,C.mul,C.mul,hb,C.mul,sq (t*w),C.mul,C.mul,ht]
    unfold m j at *
    omega
  apply hψ hne
  ext w
  have H (v : R) (hv : survives P ψ a b v k) : ψ (phase a b v (t*w)) = 1 := by
    unfold t
    rw [pow_add,mul_assoc]
    exact hv _
  have hd : phase a b x (t*w) + phase a b y (t*w) = b*(x-y)^2*t*w := by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq]
    have hz' := hz w
    rw [CharTwo.sub_eq_add] at hz'
    unfold phase
    rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
    linear_combination hz' + (t*w) * (CharTwo.add_self_eq_zero a)
  change ψ (b*(x-y)^2*t*w) = 1
  rw [← hd,AddChar.map_add_eq_mul,H x hx,H y hy,mul_one]

theorem shiftInv {R : Type} [CommRing R] (u : Rˣ) (d : R) (hd : d^3 = 0) :
    (↑u + d) * (↑(u⁻¹) - d*(↑(u⁻¹):R)^2 + d^2*(↑(u⁻¹):R)^3) = 1 := by
  linear_combination (1-d*↑(u⁻¹)+d^2*(↑(u⁻¹):R)^2) * u.mul_inv +
    (↑(u⁻¹):R)^3 * hd

def shift (d : R) (hd : d^3 = 0) : Equiv.Perm Rˣ :=
  let f : Rˣ → Rˣ := fun u => Units.mkOfMulEqOne _ _ (shiftInv u d hd)
  { toFun := f, invFun := f
    left_inv := fun u => Units.ext (show (↑u+d)+d=(u:R) by
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero])
    right_inv := fun u => Units.ext (show (↑u+d)+d=(u:R) by
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]) }

theorem phaseAdd {R : Type} [CommRing R] [CharP R 2] (a b x d d' : R) :
    phase a b x (d+d') = phase a b x d + phase a b x d' := by
  unfold phase
  rw [CharTwo.add_sq]
  ring

theorem phaseSum (ψ : AddChar R ℂ) (a b x : R) (k : ℕ)
    (hs : ¬survives P ψ a b x k) :
    ∑ y, ψ (phase a b x (P.π^k*y)) = 0 := by
  unfold survives at hs
  push Not at hs
  obtain ⟨z,hz⟩ := hs
  let v := fun y => ψ (phase a b x (P.π^k*y))
  have h := Equiv.sum_comp (Equiv.addLeft z) v
  simp only [v,Equiv.coe_addLeft,mul_add,phaseAdd,AddChar.map_add_eq_mul,← mul_sum] at h
  exact (mul_eq_zero.mp (show (ψ (phase a b x (P.π^k*z))-1) *
      (∑ y, ψ (phase a b x (P.π^k*y))) = 0 by rw [sub_mul,h,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr hz)

variable [DecidableEq R]
open scoped Classical
def active (P : Uniformizer C) (ψ : AddChar R ℂ) (a b : R) (k : ℕ) : Finset Rˣ :=
  {u | survives P ψ a b ↑(u⁻¹) k}

theorem shiftSum (ψ : AddChar R ℂ) (a b d : R) (hd : d^3 = 0) :
    kl ψ a b = ∑ u : Rˣ, ψ (a*↑u+b*↑(u⁻¹))*ψ (phase a b ↑(u⁻¹) d) := by
  unfold kl
  rw [← Equiv.sum_comp (shift d hd)]
  refine sum_congr rfl fun u _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  change a * (↑u+d) + b*(↑(u⁻¹) - d*(↑(u⁻¹):R)^2 + d^2*(↑(u⁻¹):R)^3) = _
  unfold phase
  ring

theorem localized (ψ : AddChar R ℂ) (a b : R) (k : ℕ) (hk : C.e ≤ 3*k) :
    kl ψ a b = ∑ u ∈ active P ψ a b k, ψ (a*↑u+b*↑(u⁻¹)) := by
  have hzero (y : R) : (P.π^k*y)^3 = 0 := by
    rw [mul_pow,← pow_mul]
    have ht : P.π^(k*3) = 0 := (P.detects _).mp (by rw [uniformizerPower]; omega)
    rw [ht,zero_mul]
  apply mul_left_cancel₀ (show (Fintype.card R : ℂ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α:=R)).ne')
  calc
    _ = ∑ _y : R, kl ψ a b := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ y : R, ∑ u : Rˣ, ψ (a*↑u+b*↑(u⁻¹))*ψ (phase a b ↑(u⁻¹) (P.π^k*y)) :=
      sum_congr rfl fun y _ => shiftSum ψ a b _ (hzero y)
    _ = _ := by
      rw [sum_comm,active,sum_filter,mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← mul_sum]
      split
      next h =>
        unfold survives at h
        simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one]
        rw [mul_comm]
      next h => rw [phaseSum P ψ a b _ k h,mul_zero,mul_zero]

include P in
theorem localizedBound (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b : R)
    (hb : C.v b = 0) (k : ℕ) (hk : k = (C.e+2)/3) :
    ‖kl ψ a b‖ ≤ (C.q : ℝ)^(C.e-(C.e-k+1)/2) := by
  rw [localized P ψ a b k (by omega)]
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show #(active P ψ a b k) ≤ C.q^(C.e-(C.e-k+1)/2) by
    by_cases hn : (active P ψ a b k).Nonempty
    · obtain ⟨u,hu⟩ := hn
      rw [← C.count _ (by omega)]
      apply card_le_card_of_injOn (fun v : Rˣ => (↑(v⁻¹):R) - ↑(u⁻¹))
      · intro v hv
        exact mem_filter.mpr ⟨mem_univ _,classCongruence P ψ hψ a b _ _ hb k hk
          (mem_filter.mp hv).2 (mem_filter.mp hu).2⟩
      · intro v _ w _ h
        exact inv_injective (Units.ext (sub_left_inj.mp h))
    · simp [not_nonempty_iff_eq_empty.mp hn])

theorem primePowerCases (r : ℕ) :
    (let e := 3*r; let k := (e+2)/3; e-(e-k+1)/2 = 2*r) ∧
    (let e := 3*r+2; let k := (e+2)/3; e-(e-k+1)/2 = 2*r+1) ∧
    (let e := 3*r+1; let k := (e+2)/3; (e-k+1)/2 = r) := by
  dsimp
  omega

end
end AffineShiftedStrip.Kloosterman
