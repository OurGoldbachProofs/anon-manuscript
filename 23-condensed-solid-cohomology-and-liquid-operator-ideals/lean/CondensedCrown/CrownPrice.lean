import CondensedZenith.DirectExponent

noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Crown

variable {ι α : Type} [Fintype ι] {q : ℕ} {t x z : ℝ} {A B : ι → ι → ℝ}

def Priced (q : ℕ) (A : ι → ι → ℝ) (t : ℝ) :=
  HalfCost A ((Fintype.card ι:ℝ) * (q:ℝ)^t)

lemma Priced.mono (h : Priced q A t) (hq : 1 ≤ (q:ℝ)) (hx : t ≤ x) : Priced q A x :=
  HalfCost.mono h (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq hx) (Nat.cast_nonneg _))

lemma enlarge (hq : 0 < (q:ℝ)) {a : ℝ} (ha : a ≤ (q:ℝ)^x) (h : x+t ≤ z) (hq' : 1 ≤ (q:ℝ)) :
    a * ((Fintype.card ι:ℝ) * (q:ℝ)^t) ≤ (Fintype.card ι:ℝ) * (q:ℝ)^z := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← Real.rpow_add hq]
  exact Real.rpow_le_rpow_of_exponent_le hq' h

lemma Priced.scale (h : Priced q A t) (hq : 1 ≤ (q:ℝ)) (c : ℝ) (hc : |c| ≤ (q:ℝ)^x) :
    Priced q (fun i j => c * A i j) (x+t) :=
  ((HalfCost.scale h c).mono (enlarge (by linarith) hc le_rfl hq))

lemma Priced.plus (h : Priced q A t) (h' : Priced q B t) (hq : 4 ≤ (q:ℝ)) :
    Priced q (fun i j => A i j + B i j) (t+1) := by
  refine (Descent.append_cost h h').mono ?_
  rw [Real.rpow_add (by linarith : 0 < (q:ℝ)),Real.rpow_one]
  have hh : 0 ≤ (Fintype.card ι:ℝ) * (q:ℝ)^t := by positivity
  linarith only [mul_le_mul_of_nonneg_left hq hh]

lemma Priced.zero (q : ℕ) (t : ℝ) : Priced q (fun _ _ : ι => 0) t := by
  exact (direct_cost _ (le_refl (0:ℝ)) (fun _ _ => by simp)).mono (by
    rw [mul_zero]; positivity)

lemma Priced.avg [Fintype α] (hq : 1 ≤ (q:ℝ)) (M : α → ι → ι → ℝ)
    (hp : 0 < (Fintype.card α:ℝ)) (hc : (Fintype.card α:ℝ) ≤ (q:ℝ)^x)
    (h : ∀ i, Priced q (M i) t) :
    Priced q (fun i j => (Fintype.card α:ℝ)⁻¹ * ∑ a, M a i j) (x+t) :=
  (Approx.average hp (by positivity : 0 ≤ (Fintype.card ι:ℝ) * (q:ℝ)^t) M h).mono
    (enlarge (by linarith) hc le_rfl hq)

lemma Priced.sum [Fintype α] (hq : 1 ≤ (q:ℝ)) (M : α → ι → ι → ℝ)
    (hc : (Fintype.card α:ℝ) ≤ (q:ℝ)^x) (h : ∀ i, Priced q (M i) t) :
    Priced q (fun i j => ∑ a, M a i j) (2*x+t) := by
  have he : (Fintype.card α:ℝ)^2 ≤ (q:ℝ)^(2*x) := by
    rw [mul_comm,Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
  exact (HalfCost.sum (M := M) (by positivity : 0 ≤ (Fintype.card ι:ℝ) * (q:ℝ)^t) h).mono
    (enlarge (by linarith) he le_rfl hq)

lemma Priced.rangeSum (hq : 1 ≤ (q:ℝ)) (M : ℕ → ι → ι → ℝ) (S : Finset ℕ)
    (hc : S.card ≤ q) (h : ∀ i ∈ S, Priced q (M i) t) :
    Priced q (fun i j => ∑ a ∈ S, M a i j) (2*1+t) := by
  have hh := Priced.sum (x := 1) hq (fun a : S => M a)
    (by rw [Real.rpow_one,Fintype.card_coe]; exact_mod_cast hc)
    (fun i => h i i.property)
  simp_rw [← Finset.sum_attach S]
  exact hh

end CondensedCrown.Crown
