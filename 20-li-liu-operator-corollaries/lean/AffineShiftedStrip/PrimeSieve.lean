import AffineShiftedStrip.LargeSieve

namespace AffineShiftedStrip.Sieve
open Polynomial Places Singular PrimeLayers Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K] {n k : ℕ}

theorem lambda_point (p : Monics K n) :
    0 ≤ mangoldt p.val ∧ mangoldt p.val ≤ n := by
  unfold mangoldt
  split
  next h =>
    obtain ⟨j,hj,he⟩ := h.choose_spec
    refine ⟨by positivity, Nat.cast_le.mpr ?_⟩
    have hd := p.2.2
    rw [he,natDegree_pow] at hd
    exact (Nat.le_mul_of_pos_left _ hj).trans_eq hd
  exact ⟨le_rfl,by positivity⟩
variable [Fintype K]

theorem monic_mass (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    let := monicType K n
    (∑ p : Monics K n, mangoldt p.val) ≤ (Fintype.card K:ℝ)^n := by
  let := monicType K n
  refine le_trans (le_of_eq ?_) (mass_le (1 : K[X]) n)
  rw [mass,layer]
  simp only [isCoprime_one_right,filter_true]
  exact (sum_image Subtype.val_injective.injOn).symm

theorem lambda_energy (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    let := monicType K n
    (∑ p : Monics K n, ‖(mangoldt p.val : ℂ)‖ ^ 2) ≤ n*(Fintype.card K:ℝ)^n := by
  let := monicType K n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (monic_mass K n) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Complex.norm_real,Real.norm_eq_abs, sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (lambda_point p).2 (lambda_point p).1

theorem monic_S {g : K[X]} (n : ℕ) (χ : MulChar (AdjoinRoot g) ℂ) :
    let := monicType K n
    S n χ = ∑ p : Monics K n, (mangoldt p.val:ℂ)*χ (AdjoinRoot.mk g p.val) := by
  let := monicType K n
  unfold PrimeLayers.S layer
  rw [sum_filter,sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro p _
  split
  · rfl
  next h =>
    rw [χ.map_nonunit (mt unit_residue.mp h),mul_zero]

def primitiveMoment (K : Type*) [Field K] [Fintype K] (k n : ℕ) : ℝ :=
  let := monicType K k
  ∑ g : Monics K k, let := charType g
    ∑ χ : MulChar (AdjoinRoot g.val) ℂ with Primitive χ, ‖S n χ‖ ^ 2

theorem prime_largeSieve (K : Type*) [Field K] [Fintype K] (k n : ℕ) :
    primitiveMoment K k n ≤ (Fintype.card K:ℝ)^(max n (2*k)) * (n*(Fintype.card K:ℝ)^n) := by
  let := monicType K k
  let := monicType K n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lambda_energy K n) (by positivity))
  refine le_trans (le_of_eq ?_) (largeSieve k n (fun p : Monics K n => (mangoldt p.val:ℂ)))
  unfold primitiveMoment
  refine sum_congr rfl fun g _ => ?_
  let := charType g
  exact sum_congr rfl fun χ _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (monic_S n χ)

theorem primitive_count (g : Monics K k) :
    let := charType g
    (univ.filter (Primitive (R := AdjoinRoot g.val))).card ≤ (Fintype.card K)^k := by
  let := charType g
  let := residueType g
  refine (card_filter_le _ _).trans ?_
  rw [card_univ,Fintype.card_congr (MulChar.mulEquiv_units (AdjoinRoot g.val) ℂ).some.toEquiv]
  exact (Fintype.card_le_of_injective _ Units.val_injective).trans_eq
    ((quotient_size _ g.2.1).trans (by rw [g.2.2]))

theorem prime_pointwise (d : ℕ)
    (weil : ∀ g : Monics K k, ∀ χ : MulChar (AdjoinRoot g.val) ℂ, Primitive χ →
       ‖S n χ‖ ^ 2 ≤ (d:ℝ)^2 * (Fintype.card K:ℝ)^n) :
    primitiveMoment K k n ≤ (Fintype.card K:ℝ)^(2*k) * ((d:ℝ)^2 * (Fintype.card K:ℝ)^n) := by
  let := monicType K k
  rw [two_mul,pow_add,mul_assoc]
  let q : ℝ := Fintype.card K
  let B := (d:ℝ)^2 * q^n
  have hb : 0 ≤ B := by unfold B q; positivity
  calc
    _ ≤ ∑ _ : Monics K k, q^k * B := by
      unfold primitiveMoment
      apply sum_le_sum
      intro g _
      let := charType g
      refine (sum_le_sum (g := fun _ => B) (fun χ hx => weil g χ (mem_filter.mp hx).2)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (primitive_count g)).trans_eq
        (Nat.cast_pow _ _)) hb
    _ = _ := by rw [sum_const,card_univ,monic_card,nsmul_eq_mul,Nat.cast_pow]

end
end AffineShiftedStrip.Sieve
