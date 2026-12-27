module

public import EffectiveMordellWeilBSD.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

/-- Columns are squared orthogonal coordinates in a flag chosen by
successive minima. The domain indexes nonzero lattice vectors. -/
structure Flag {r : ℕ} {X : Type*} (E : X → Fin r → ℝ) (μ : Fin r → ℝ) : Prop where
  positive : ∀ i, 0 < μ i
  nonneg : ∀ x i, 0 ≤ E x i
  order : Monotone μ
  level : ∀ x, ∃ j, μ j ≤ ∑ i, E x i ∧ ∀ i, j < i → E x i = 0

/-- First-minimum bound in diagonal metrics, with determinant of the
original Gram matrix D and dimension-dependent factor K. -/
def Packing {r : ℕ} {X : Type*} (E : X → Fin r → ℝ) (D K : ℝ) : Prop :=
  ∀ w : Fin r → ℝ, (∀ i, 0 < w i) → (∀ x, 1 ≤ ∑ i, E x i * w i) →
    1 ≤ K*D*∏ i, w i

theorem compressFlag {r : ℕ} {X : Type*} {E : X → Fin r → ℝ} {μ : Fin r → ℝ}
    (f : Flag E μ) (x : X) : 1 ≤ ∑ i, E x i * (μ i)⁻¹ := by
  obtain ⟨j,hj,hz⟩ := f.level x
  calc
    1 = μ j * (μ j)⁻¹ := (mul_inv_cancel₀ (f.positive j).ne').symm
    _ ≤ (∑ i, E x i) * (μ j)⁻¹ :=
      mul_le_mul_of_nonneg_right hj (inv_nonneg.mpr (f.positive j).le)
    _ = ∑ i, E x i * (μ j)⁻¹ := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases le_or_gt i j with h | h
      · have hi := one_div_le_one_div_of_le (f.positive i) (f.order h)
        simp only [one_div] at hi
        exact mul_le_mul_of_nonneg_left hi (f.nonneg x i)
      · simp [hz i h]

theorem minkowskiSecond {r : ℕ} {X : Type*} {E : X → Fin r → ℝ} {μ : Fin r → ℝ}
    {D K : ℝ} (f : Flag E μ) (pack : Packing E D K) :
    ∏ i, μ i ≤ K*D := by
  have h := pack (fun i => (μ i)⁻¹) (fun i => inv_pos.mpr (f.positive i)) (compressFlag f)
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv] at h
  exact (one_le_div (Finset.prod_pos fun i _ => f.positive i)).mp h

theorem ballVersion {r : ℕ} {X : Type*} {E : X → Fin r → ℝ} {μ : Fin r → ℝ}
    {D v : ℝ} (f : Flag E μ) (pack : Packing E D (((2:ℝ)^r/v)^2))
    (hv : 0 < v) : v^2*(∏ i, μ i) ≤ (2:ℝ)^(2*r)*D := by
  have h := mul_le_mul_of_nonneg_left (minkowskiSecond f pack) (sq_nonneg v)
  refine h.trans_eq ?_
  rw [mul_comm 2 r, pow_mul]
  field_simp

theorem lowerDet {r : ℕ} {μ : Fin r → ℝ} {D K m : ℝ}
    (h : ∏ i, μ i ≤ K*D) (hm : 0 ≤ m) (lower : ∀ i, m ≤ μ i) :
    m^r ≤ K*D := by
  have w : ∏ _i : Fin r, m ≤ ∏ i, μ i :=
    Finset.prod_le_prod₀ (fun _ _ => hm) (fun i _ => lower i)
  simpa using w.trans h

theorem individualMinimum {r : ℕ} {μ : Fin r → ℝ} {D K m : ℝ}
    (h : ∏ i, μ i ≤ K*D) (hm : 0 < m) (lower : ∀ i, m ≤ μ i) (j : Fin r) :
    μ j ≤ K*D / m^(r-1) := by
  have w : (∏ _i ∈ Finset.univ.erase j, m) ≤ ∏ i ∈ Finset.univ.erase j, μ i :=
    Finset.prod_le_prod₀ (fun _ _ => hm.le) (fun i _ => lower i)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at w
  apply (le_div_iff₀ (pow_pos hm _)).mpr
  exact (mul_le_mul_of_nonneg_left w (hm.le.trans (lower j))).trans
    ((Finset.mul_prod_erase _ μ (Finset.mem_univ j)).le.trans h)

/-- If the primitive projection has index at least two, the orthogonal
component costs at most a quarter. Size reduction treats the earlier axes. -/
theorem reducedStep {j : ℕ} {q μ z : ℝ} {err : Fin j → ℝ}
    (hμ : 0 ≤ μ) (hq : q ≤ μ ∨
      (q = z + ∑ i, err i) ∧ z ≤ μ/4 ∧ ∀ i, err i ≤ μ/4) :
    q ≤ max 1 (((j:ℝ)+1)/4)*μ := by
  rcases hq with h|⟨h,hz,he⟩
  · exact h.trans (le_mul_of_one_le_left hμ (le_max_left _ _))
  have a : ∑ i, err i ≤ ∑ _i : Fin j, μ/4 :=
    Finset.sum_le_sum fun i _ => he i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ)
  linarith

theorem basisHeight {r : ℕ} {μ q : Fin r → ℝ} {D K m : ℝ}
    (h : ∏ i, μ i ≤ K*D) (hm : 0 < m) (lower : ∀ i, m ≤ μ i)
    (reduced : ∀ i : Fin r, q i ≤ max 1 (((i.val:ℝ)+1)/4)*μ i)
    (j : Fin r) : q j ≤ max 1 ((r:ℝ)/4)*(K*D / m^(r-1)) := by
  have hl := hm.le.trans (lower j)
  have hj : (j.val:ℝ)+1 ≤ r := by exact_mod_cast j.isLt
  apply (reduced j).trans
  exact mul_le_mul (max_le_max le_rfl (by linarith)) (individualMinimum h hm lower j)
    hl (by positivity)

theorem lllSum {n : ℕ} {v M : ℝ} (hv : v ≤ ∑ i ∈ Finset.range n, (2:ℝ)^i*M)
    (hm : 0 ≤ M) : v ≤ (2:ℝ)^n*M := by
  have h : (∑ i ∈ Finset.range n, (2:ℝ)^i*M) + M = 2^n*M := by
    clear hv
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  linarith

theorem rankOne {q D M : ℝ} (h : D = q) (u : D ≤ M) : q ≤ M := h ▸ u

theorem gaussBounds {x y t D : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (red : 4*t^2 ≤ x^2) (det : D = x*y-t^2) :
    3*x^2 ≤ 4*D ∧ y ≤ 4*D/(3*x) := by
  have hxy := mul_le_mul_of_nonneg_left hy hx.le
  constructor
  · nlinarith only [red,det,hxy]
  · apply (le_div_iff₀ (by positivity : 0 < 3*x)).mpr
    nlinarith only [red,det,hxy]

theorem rankThree {μ : Fin 3 → ℝ} {D m : ℝ} (hm : 0 < m)
    (lower : ∀ i, m ≤ μ i) (h : ∏ i, μ i ≤ 2*D) (j : Fin 3) :
    μ j ≤ 2*D / m^2 := individualMinimum h hm lower j

#print axioms compressFlag
#print axioms minkowskiSecond
#print axioms ballVersion
#print axioms lowerDet
#print axioms individualMinimum
#print axioms reducedStep
#print axioms basisHeight
#print axioms lllSum
#print axioms rankOne
#print axioms gaussBounds
#print axioms rankThree

end EffectiveMordellWeilBSD
