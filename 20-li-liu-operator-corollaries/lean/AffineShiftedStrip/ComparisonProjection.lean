import AffineShiftedStrip.LiftedSchur

/-! Counting Parseval for the comparison frequencies. The family Γ is
written additively (use Additive for multiplicative groups). The three
weights are pushed forward together, with the phase in the third weight. -/
namespace AffineShiftedStrip.Comparison
open Finset Matrix LineFrame
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

section Fourier
variable {G M N D : Type*} [AddCommGroup G] [Fintype G]

def transform (f : G → ℂ) (χ : AddChar G ℂ) := ∑ g, f g * χ g

theorem inverse (f : G → ℂ) (x : G) :
    ∑ χ, transform f χ * conj (χ x) = Fintype.card G * f x := by
  classical
  simp only [transform,sum_mul,mul_assoc]
  simp only [← AddChar.inv_apply_eq_conj,← div_eq_mul_inv,
    ← AddChar.map_sub_eq_div]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero]
  rw [sum_ite_eq' _ x,ite_eq_left (mem_univ _),mul_comm]

theorem parseval (f : G → ℂ) :
    energy f = (Fintype.card G : ℝ)⁻¹ * ∑ χ, ‖transform f χ‖^2 := by
  have e : ∑ χ, transform f χ * conj (transform f χ) =
      Fintype.card G * ∑ x, f x * conj (f x) := by
    have h (χ : AddChar G ℂ) : conj (transform f χ) = ∑ x, conj (χ x) * conj (f x) := by
      simp [transform,mul_comm]
    simp only [h,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,inverse]
  simp only [Complex.mul_conj,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    Complex.ofReal_inj] at e
  simp only [energy,Complex.sq_norm,e]
  rw [inv_mul_cancel_left₀ (by positivity)]

variable [Fintype M] [Fintype N] [Fintype D]

def moment {I : Type*} [Fintype I] (m : I → G) (f : I → ℂ) (χ : AddChar G ℂ) :=
  ∑ i, f i * χ (m i)

variable [DecidableEq G]

def packet (m : M → G) (n : N → G) (b : D → G) (f : M → ℂ) (g : N → ℂ) (p : D → ℂ)
    (x : G) :=
  ∑ t : M × N × D with m t.1 + n t.2.1 + b t.2.2 = x, f t.1 * g t.2.1 * p t.2.2

theorem packet_transform (m : M → G) (n : N → G) (b : D → G)
    (f : M → ℂ) (g : N → ℂ) (p : D → ℂ) (χ : AddChar G ℂ) :
    transform (packet m n b f g p) χ =
      moment m f χ * moment n g χ * moment b p χ := by
  let key := fun t : M × N × D => m t.1 + n t.2.1 + b t.2.2
  calc
    _ = ∑ t : M × N × D, f t.1 * g t.2.1 * p t.2.2 * χ (key t) := by
      rw [← sum_fiberwise univ key (fun t => f t.1 * g t.2.1 * p t.2.2 * χ (key t))]
      apply sum_congr rfl
      intro x _
      rw [packet,sum_mul]
      exact sum_congr rfl fun t ht => by rw [show key t = x from (mem_filter.mp ht).2]
    _ = _ := by
      simp only [moment,key,Fintype.sum_prod_type,AddChar.map_add_eq_mul]
      rw [sum_mul,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum _ _ (f a * χ (m a)),sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

end Fourier

section Kernel
variable {X : Type*} [Fintype X]

theorem counting_schur (K : Matrix X X ℂ) (u : X → ℂ) {B : ℝ}
    (row : ∀ x, ∑ y, ‖K x y‖ ≤ B) (col : ∀ y, ∑ x, ‖K x y‖ ≤ B) :
    ‖star u ⬝ᵥ (K *ᵥ u)‖ ≤ B * energy u := by
  have hr (x : X) : ∑ y, ‖K x y‖ * ‖u x‖^2 ≤ B * ‖u x‖^2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row x) (sq_nonneg _)
  have hc (y : X) : ∑ x, ‖K x y‖ * ‖u y‖^2 ≤ B * ‖u y‖^2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (col y) (sq_nonneg _)
  have h (x : X) : ‖star (u x) * (K *ᵥ u) x‖ ≤
      (∑ y, (‖K x y‖ * ‖u x‖^2 + ‖K x y‖ * ‖u y‖^2))/2 := by
    simp only [mulVec,dotProduct,mul_sum,Finset.sum_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_mul,norm_mul,norm_star]
    linarith only [mul_nonneg (norm_nonneg (K x y)) (sq_nonneg (‖u x‖-‖u y‖))]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) fun x _ => h x).trans
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun x y => ‖K x y‖ * ‖u y‖ ^ 2)]
  have h₁ := sum_le_sum (s := univ) fun x _ => hr x
  have h₂ := sum_le_sum (s := univ) fun y _ => hc y
  unfold energy
  rw [mul_sum]
  linarith only [h₁,h₂]

/-- If the two remaining blocks of L digits distinguish the nonzero
slots and their phases are on the unit disk, a row has mass ≤ q^(2L). -/
theorem digit_bound {F : Type*} [Fintype F] {L : ℕ} (k : X → ℂ)
    (code : X → (Fin L → F) × (Fin L → F))
    (inj : ∀ x y, k x ≠ 0 → k y ≠ 0 → code x = code y → x = y)
    (unit : ∀ x, ‖k x‖ ≤ 1) : ∑ x, ‖k x‖ ≤ (Fintype.card F:ℝ)^(2*L) := by
  classical
  let s := univ.filter fun x => k x ≠ 0
  have hb : s.card ≤ Fintype.card F^(2*L) := by
    have h := card_le_card_of_injOn (s := s) (t := univ) code (fun _ _ => mem_univ _)
      (fun x hx y hy => inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    simpa [Fintype.card_fun,two_mul,pow_add] using h
  rw [← sum_filter_of_ne (p := fun x => k x ≠ 0) (fun _ _ hn => norm_ne_zero_iff.mp hn)]
  apply (sum_le_card_nsmul s _ 1 (fun x _ => unit x)).trans
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast hb

end Kernel

variable {ι N D : Type*} {G M : ι → Type*} [Fintype ι] [Fintype N] [Fintype D]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)] [∀ i, Fintype (M i)]

/-- The normalized single-frequency bound with all gcd classes present.
The kernel may couple different classes. -/
theorem frequency_projection
    (m : ∀ i, M i → G i) (n : ∀ i, N → G i) (b : ∀ i, D → G i)
    (f : ∀ i, M i → ℂ) (g : N → ℂ) (p : D → ℂ) (K : Matrix (Sigma G) (Sigma G) ℂ)
    {B Y V : ℝ} (hY : 0 ≤ Y)
    (row : ∀ x, ∑ y, ‖K x y‖ ≤ B) (col : ∀ y, ∑ x, ‖K x y‖ ≤ B) :
    let u : Sigma G → ℂ := fun x => packet (m x.1) (n x.1) (b x.1) (f x.1) g p x.2
    ‖star u ⬝ᵥ (K *ᵥ u)‖ / (Y * V^2) ≤
      B / (Y * V^2) * ∑ i, (Fintype.card (G i) : ℝ)⁻¹ * ∑ χ : AddChar (G i) ℂ,
        ‖moment (m i) (f i) χ * moment (n i) g χ‖^2 * ‖moment (b i) p χ‖^2 := by
  intro u
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (counting_schur K u row col).trans_eq
  congr 1
  rw [energy,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  have he := parseval (packet (m i) (n i) (b i) (f i) g p)
  simpa only [energy,u,packet_transform,norm_mul,mul_pow] using he

end
end AffineShiftedStrip.Comparison
