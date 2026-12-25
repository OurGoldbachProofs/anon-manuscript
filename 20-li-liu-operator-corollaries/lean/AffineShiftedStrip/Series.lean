import AffineShiftedStrip.SingularSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open PowerSeries
open scoped Classical

def geom (q : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (fun n => q^n)

theorem geom_mul (q : ℝ) : (1 - C q * X) * geom q = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul]
  cases n with
  | zero => simp [geom,coeff_zero_eq_constantCoeff]
  | succ i => simp [coeff_succ_X_mul,geom,pow_succ,mul_comm]

theorem geom_inv (q : ℝ) : geom q = (1 - C q * X)⁻¹ := by
  have he := congrArg (fun z => (1 - C q * X)⁻¹ * z) (geom_mul q)
  simpa only [← mul_assoc,PowerSeries.inv_mul_cancel (1 - C q * X) (by simp),one_mul,mul_one] using he

theorem geom_weight (F : ℝ⟦X⟧) (q : ℝ) (r : ℕ) :
    coeff r (F * geom q) = ∑ i ∈ range (r+1), coeff i F * q^(r-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i F * coeff j (geom q))]
  simp [geom]

theorem geom_total (F : ℝ⟦X⟧) (r : ℕ) :
    coeff r (F * geom 1) = ∑ i ∈ range (r+1), coeff i F := by
  simp [geom_weight]

def kappa (q : ℝ) (F : ℝ⟦X⟧) (r : ℕ) :=
  coeff r F - (q-1) * ∑ i ∈ range r, coeff i F

theorem kappa_formula (q : ℝ) (F : ℝ⟦X⟧) (r : ℕ) :
    kappa q F r = coeff r ((1 - C q * X) * (1-X)⁻¹ * F) := by
  have he : (1 - C q * X) * (1-X)⁻¹ * F =
      F * geom 1 - C q * (X * (F * geom 1)) := by
    rw [geom_inv,map_one,one_mul]; ring
  rw [he,map_sub,coeff_C_mul,geom_total,kappa]
  cases r with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ i => rw [coeff_succ_X_mul,geom_total,sum_range_succ _ (i+1)]; ring

/-- The local generating function with the free geometric factor removed. -/
def atom (Q : ℝ) (j : ℕ) (h c : Prop) : ℝ⟦X⟧ :=
  C (factor Q c True - factor Q c h) * X^j + C (factor Q c h)

def localBase (Q : ℝ) (h : Prop) := if Q = 2 then 2 else if h then ratio Q else baseline Q

def adjusted (Q : ℝ) (j : ℕ) (h c : Prop) : ℝ⟦X⟧ :=
  if h then 1
  else if Q = 2 then (if c then 1-X^j else X^j)
  else if c then C ((Q-1)/(Q-2)) * (1-X^j)
  else 1 + C (1/(Q-2)) * X^j

theorem substitute (Q : ℝ) (hq : 2 ≤ Q) (j : ℕ) (h c : Prop) (cop : h → ¬ c) :
    atom Q j h c = C (localBase Q h) * adjusted Q j h c := by
  by_cases h2 : Q = 2
  · subst Q
    by_cases hh : h
    · norm_num [localBase,adjusted,atom,factor,baseline,ratio,hh,cop hh]
    by_cases hc : c <;> norm_num [localBase,adjusted,atom,factor,baseline,ratio,hh,hc]
    ring
  by_cases hh : h
  · simp [localBase,adjusted,atom,factor,hh,cop hh,h2]
  have he := base_adjust (lt_of_le_of_ne hq (Ne.symm h2))
  by_cases hc : c
  · simp only [atom,factor,hc,hh,ite_true,ite_false,localBase,adjusted,ite_eq_right h2]
    rw [← he,map_sub,map_zero,map_mul]; ring
  · have hd : ratio Q - baseline Q = baseline Q * (1/(Q-2)) := by
      rw [← he]; have h' : 0 < Q-2 := by grind
      field_simp; ring
    simp only [atom,factor,hc,hh,ite_false,ite_true,localBase,adjusted,ite_eq_right h2]
    rw [hd,map_mul]; ring

variable {ι : Type*} [Fintype ι]

def masses (q : ℝ) (Q : ι → ℝ) (j : ι → ℕ) (h c : ι → Prop) :=
  (∏ i, atom (Q i) (j i) (h i) (c i)) * geom q

theorem multiple_count {M : Type*} [Fintype M] (q : ℝ) (Q : ι → ℝ)
    (j : ι → ℕ) (h c : ι → Prop) (r : ℕ) (D : M → ι → Prop)
    (hm : ∀ t : Finset ι, (∑ u : M, if ∀ i ∈ t, D u i then (1:ℝ) else 0) =
      if ∑ i ∈ t, j i ≤ r then q ^ (r - ∑ i ∈ t, j i) else 0) :
    (∑ u : M, S Q c (fun i => h i ∨ D u i)) = coeff r (masses q Q j h c) := by
  let w (i : ι) := factor (Q i) (c i) (h i)
  let v (i : ι) := factor (Q i) (c i) True - w i
  have e (u : M) (i : ι) : factor (Q i) (c i) (h i ∨ D u i) =
      v i * (if D u i then (1:ℝ) else 0) + w i := by
    by_cases hd : D u i <;> simp [v,hd,w]
  simp only [S, e, prod_add,masses,atom,sum_mul,map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have ind (u : M) : (∏ i ∈ t, if D u i then (1:ℝ) else 0) =
      if ∀ i ∈ t, D u i then (1:ℝ) else 0 := by
    rw [prod_ite_zero (p := D u) (f := fun _ => (1:ℝ)),prod_const_one]
    split_ifs <;> rfl
  change _ = coeff r (((∏ i ∈ t, C (v i) * X ^ j i) *
    ∏ i ∈ univ \ t, C (w i)) * geom q)
  simp only [prod_mul_distrib,ind,← sum_mul,← mul_sum,hm,← map_prod,
    prod_pow_eq_pow_sum]
  rw [show ∀ a b : ℝ, ∀ d : ℕ, C a * X^d * C b * geom q =
      C a * (C b * (X^d * geom q)) by intros; ring]
  rw [coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',geom,coeff_mk]
  split <;> ring

theorem base_product (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i) (h : ι → Prop) :
    ∏ i, localBase (Q i) (h i) = B Q h := by
  unfold B primeConstant
  rw [two_product,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h2 : Q i = 2
  · simp [localBase,correction,h2]
  have he := base_adjust (lt_of_le_of_ne (hQ i) (Ne.symm h2))
  by_cases hi : h i <;> simp [localBase,correction,hi,h2,he]

theorem slope_series (q : ℝ) (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (j : ι → ℕ) (h c : ι → Prop) (cop : ∀ i, h i → ¬c i) :
    masses q Q j h c =
      C (B Q h) * (∏ i, adjusted (Q i) (j i) (h i) (c i)) * (1-C q*X)⁻¹ := by
  unfold masses
  rw [prod_congr rfl (fun i _ => substitute _ (hQ i) (j i) (h i) (c i) (cop i)),
    prod_mul_distrib,← map_prod,base_product Q hQ,geom_inv]

def extra (Q : ι → ℝ) (j : ι → ℕ) (h : ι → Prop) : ℝ⟦X⟧ :=
  ∏ i ∈ univ.filter (fun i => Q i ≠ 2 ∧ ¬h i), (1 + C (1/(Q i-2))*X^(j i))

theorem F_series (q : ℝ) (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (j : ι → ℕ) (hj : ∀ i, Q i = 2 → j i = 1) (h : ι → Prop) :
    masses q Q j h (fun _ => False) =
      C (B Q h) * X^(missing Q h) * extra Q j h * (1-C q*X)⁻¹ := by
  rw [slope_series _ _ hQ _ _ _ (fun _ _ => id),mul_assoc (C (B Q h)) (X^(missing Q h)) (extra Q j h)]
  congr 2
  unfold missing twos extra
  rw [← prod_const,prod_filter,prod_filter,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : h i
  · simp [adjusted,hi]
  by_cases h2 : Q i = 2
  · simp [adjusted,hi,h2,hj i h2]
  · simp [adjusted,hi,h2]

theorem first_kappa (q : ℝ) (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (j : ι → ℕ) (hj : ∀ i, 0 < j i) (h : ι → Prop) :
    kappa q (masses q Q j h (fun _ => False)) 0 =
      if missing Q h = 0 then B Q h else 0 := by
  rw [← admissibility _ hQ]
  simp [kappa,masses,atom,coeff_zero_eq_constantCoeff,geom,zero_pow (hj _).ne',ordinary,S]

theorem kappa_explicit (q b : ℝ) (E : ℝ⟦X⟧) (t r : ℕ) :
    kappa q (C b * X^t * E * (1-C q * X)⁻¹) r =
      if t ≤ r then b * ∑ i ∈ range (r-t+1), coeff i E else 0 := by
  rw [kappa_formula]
  have he : (1-C q*X) * (1-X)⁻¹ * (C b * X^t * E * (1-C q*X)⁻¹) =
      C b * (X^t * (E * geom 1)) * ((1-C q*X) * (1-C q*X)⁻¹) := by
    rw [geom_inv,map_one,one_mul]; ring
  rw [he,PowerSeries.mul_inv_cancel _ (by simp),mul_one,coeff_C_mul,coeff_X_pow_mul',geom_total]
  split <;> simp

theorem vanishes (q : ℝ) (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (j : ι → ℕ) (hj : ∀ i, Q i = 2 → j i = 1) (h : ι → Prop)
    (r : ℕ) (hr : r < missing Q h) :
    kappa q (masses q Q j h (fun _ => False)) r = 0 := by
  rw [F_series _ _ hQ _ hj,kappa_explicit,ite_eq_right (not_le.mpr hr)]

/-- The shifted series is read with negative indices extended by zero. -/
def read (F : ℝ⟦X⟧) (r : ℤ) := if 0 ≤ r then coeff r.toNat F else 0

def forward (Fc : ℝ⟦X⟧) (g : ℕ) (r : ℤ) := read Fc (r+g) / 2^g

def diagonal (F Fc : ℝ⟦X⟧) (g : ℕ) (r : ℤ) :=
  (if 0 ≤ r then (∑ i ∈ range r.toNat, coeff i F) + kappa 2 F r.toNat else 0) -
  forward Fc g r

theorem residual (F Fc : ℝ⟦X⟧) (g : ℕ) (r : ℤ) :
    diagonal F Fc g r = read F r - forward Fc g r := by
  unfold diagonal read kappa
  split <;> ring

theorem four_regimes (F Fc : ℝ⟦X⟧) (g : ℕ) (r : ℤ) :
    (r < -↑g → diagonal F Fc g r = 0) ∧
    (-↑g ≤ r → r < 0 → diagonal F Fc g r = -(coeff (r+g).toNat Fc / 2^g)) ∧
    (diagonal F Fc g 0 = coeff 0 F - coeff g Fc / 2^g) ∧
    (0 < r → diagonal F Fc g r = coeff r.toNat F - coeff (r+g).toNat Fc / 2^g) := by
  simp only [residual,forward,read]
  refine ⟨fun h => ?_,fun h h' => ?_,?_,fun h => ?_⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simp
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_sub]
  · simp
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]

end Singular
end AffineShiftedStrip
