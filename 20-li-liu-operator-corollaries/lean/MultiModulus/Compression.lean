import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MultiModulus

/-- Nonreal roots of q(1-q)=r lie on the critical line. -/
theorem nonrealLine (q : ℂ) (r : ℝ) (h : q*(1-q) = r) (hne : q.im ≠ 0) :
    q.re = 1/2 := by
  have e := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.sub_re,
    Complex.one_re, Complex.ofReal_im] at e
  have z : q.im * (1-2*q.re) = 0 := by linarith
  linarith [(mul_eq_zero.mp z).resolve_left hne]

theorem rightUnique (q p r : ℝ) (hq : q*(1-q) = r) (hp : p*(1-p) = r)
    (a : 1/2 < q) (b : 1/2 < p) : q = p := by
  have h : (q-p)*(1-q-p)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))

/-- One real right root per eigenvalue with modulus above the strict cutoff.
    The parameter c is 4 times the square of the normalization. -/
theorem strictRoot (σ c d s : ℝ) (hσ : 1/2 ≤ σ) (hc : 0 < c) (hs : 0 < s) :
    (∃ q : ℝ, σ < q ∧ c*s^2*(q*(1-q)) = d^2) ↔ d^2 < c*s^2*(σ*(1-σ)) := by
  have hp : 0 < c*s^2 := by positivity
  constructor
  · rintro ⟨q, hq, he⟩
    rw [← he]
    apply mul_lt_mul_of_pos_left _ hp
    linarith [mul_pos (sub_pos.mpr hq) (show 0 < q+σ-1 by linarith)]
  · intro h
    let t := 1/4 - d^2/(c*s^2)
    have ht : (σ-1/2)^2 < t := by
      have e : d^2/(c*s^2) < σ*(1-σ) :=
        (div_lt_iff₀ hp).mpr (by linarith)
      unfold t
      linarith
    have ht0 : 0 ≤ t := le_trans (sq_nonneg _) ht.le
    have eq := Real.sq_sqrt ht0
    refine ⟨1/2+Real.sqrt t, ?_, ?_⟩
    · have e : σ-1/2 < Real.sqrt t := by
        apply (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp
        rwa [eq]
      linarith
    · have he : (1/2+Real.sqrt t)*(1-(1/2+Real.sqrt t)) = d^2/(c*s^2) := by
        unfold t at eq ⊢
        linarith
      rw [he, mul_div_cancel₀ _ hp.ne']

/-- Finite tail counting with labels, so a repeated eigenvalue is counted repeatedly. -/
theorem rankTail {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (cut : Finset ι)
    (t : ℝ) (ht : 0 ≤ t) :
    ((s.filter fun i => t < v i).card : ℝ) * t^2 ≤
      (cut.card : ℝ)*t^2 + ∑ i ∈ s \ cut, (v i)^2 := by
  let f := s.filter fun i => t < v i
  have cc : (f.card : ℝ) ≤ (cut.card : ℝ) + ((f \ cut).card : ℝ) := by
    have h : f ⊆ cut ∪ (f \ cut) := by
      intro i hi
      by_cases h : i ∈ cut <;> simp [hi, h]
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  calc
    _ ≤ ((cut.card : ℝ) + ((f \ cut).card : ℝ))*t^2 :=
      mul_le_mul_of_nonneg_right cc (sq_nonneg t)
    _ = (cut.card : ℝ)*t^2 + ∑ _i ∈ f \ cut, t^2 := by simp [add_mul]
    _ ≤ _ := by
      apply add_le_add_right
      have sub : f \ cut ⊆ s \ cut := by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1,
          (Finset.mem_sdiff.mp hi).2⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i => (v i)^2) sub (fun i _ _ => sq_nonneg _))
      refine Finset.sum_le_sum fun i hi => ?_
      exact pow_le_pow_left₀ ht
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.le 2

/-- Input costs before minimization, with exponents to base X.
    gamma measures shrinkage of the physical window. -/
def globalCost (gamma k : ℚ) : ℚ := 19/8 - 2*(1-gamma) - k
def gridCost (gamma k : ℚ) : ℚ := 1+(1-gamma)+k/2-2*(1-gamma)-k

theorem shortScale (gamma k : ℚ) :
    min (globalCost gamma k) (gridCost gamma k) =
    -max (k-3/8-2*gamma) (k/2-gamma) := by
  unfold globalCost gridCost
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem shortEqual :
    globalCost (1/3) (2/3) > 0 ∧ gridCost (1/3) (2/3) = 0 ∧
    globalCost (0:ℚ) (3/4) = gridCost 0 (3/4) := by decide +kernel

theorem physicalThreshold (beta gamma : ℚ) :
    beta - 4*gamma - (1-3/8-2*gamma) = beta - 5/8-2*gamma := by ring

theorem balance (b rho d : ℚ) (hd : 0 ≤ d) (hb : rho ≤ b) :
    let j := (b-rho)/(d+1)
    0 ≤ j ∧ b-rho-d*j = j ∧ ∀ x : ℚ, j ≤ max x (b-rho-d*x) := by
  have h : 0 < d+1 := by linarith
  have e : b-rho-d*((b-rho)/(d+1)) = (b-rho)/(d+1) := by
    field_simp
    ring
  exact ⟨div_nonneg (sub_nonneg.mpr hb) h.le, e, fun x => by
    rcases le_total ((b-rho)/(d+1)) x with hle|hle
    · exact le_max_of_le_left hle
    · apply le_max_of_le_right
      linarith only [e, mul_le_mul_of_nonneg_left hle hd]⟩

/-- A finite spectral interface for a family of remainders. -/
structure RankBudget (n t A B W : ℝ) : Prop where
  initial : n*t ≤ A+B
  tails : ∀ j : ℝ, 1 ≤ j → n*t*j^2 ≤ 2*W*t*j^3 + A+B*j

theorem budgetCount {n t A B W : ℝ} (h : RankBudget n t A B W)
    (ht : 0 < t) (j : ℝ) (hj : 1 ≤ j)
    (hb : B*j ≤ A) (ha : A ≤ W*t*j^3) : n ≤ 4*W*j := by
  have hjp : 0 < j := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < t*j^2 by positivity)
  linarith only [h.tails j hj, hb, ha]

theorem orderChange (m : ℚ) (hm : 1 ≤ m) :
    1+(1-5/8)/(4*m-1) ≤ (9:ℚ)/8 := by
  have h : 0 < 4*m-1 := by linarith
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ h]
  linarith

theorem exactLine :
    1+(1-5/8)/3 = (9:ℚ)/8 ∧ 1+(1-5/8)/7 = (59:ℚ)/56 := by decide +kernel

end MultiModulus
#print axioms MultiModulus.nonrealLine
#print axioms MultiModulus.rightUnique
#print axioms MultiModulus.strictRoot
#print axioms MultiModulus.rankTail
#print axioms MultiModulus.shortScale
#print axioms MultiModulus.shortEqual
#print axioms MultiModulus.physicalThreshold
#print axioms MultiModulus.balance
#print axioms MultiModulus.budgetCount
#print axioms MultiModulus.orderChange
#print axioms MultiModulus.exactLine
