import ExactBezout.Cosets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Spec
open Finset
open scoped Classical

variable {G Q S I : Type} [CommGroup G] [CommGroup Q] [Fintype S]

def liftChar (f : G →* Q) (χ : Dual Q) : Dual G :=
  χ.compAddMonoidHom (MonoidHom.toAdditive f)

theorem liftInj (f : G →* Q) (hf : Function.Surjective f) :
    Function.Injective (liftChar f) := by
  intro χ ψ e
  apply AddChar.ext
  intro a
  obtain ⟨x,hx⟩ := hf a.toMul
  change χ (Additive.ofMul a.toMul) = ψ (Additive.ofMul a.toMul)
  rw [← hx]
  exact congrArg (fun ξ : Dual G => ξ (Additive.ofMul x)) e

theorem liftWave (x : S → G) (T : G →* G) (χ : Dual (G ⧸ T.range)) :
    wave x (liftChar (QuotientGroup.mk' _) χ) = wave (label x T) χ := rfl

variable [Fintype G] [DecidableEq G]

def band (T : G →* G) : Finset (Dual G) :=
  ((univ : Finset (Dual (G ⧸ T.range))).erase 0).image (liftChar (QuotientGroup.mk' _))

theorem bandPeak (x : S → G) (T : G →* G) {b : ℕ} (h : Spectrum x T b)
    {χ : Dual G} (hm : χ ∈ band T) :
    ‖wave x χ‖ ≤ ((index T * b - Fintype.card S : ℕ) : ℝ) := by
  obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hm
  rw [liftWave]
  exact h.linfty ψ (mem_erase.mp hψ).1

theorem bandEnergy (x : S → G) (T : G →* G) {b : ℕ} (h : Spectrum x T b) :
    ∑ χ ∈ band T, ‖wave x χ‖ ^ 2 ≤
      (Fintype.card S : ℝ) * ↑(index T * b - Fintype.card S : ℕ) := by
  rw [band, sum_image (liftInj _ (QuotientGroup.mk'_surjective T.range)).injOn]
  exact h.ltwo

theorem fullMoment {A : Type} [CommGroup A] [Fintype A] (x : S → A) (hx : Function.Injective x) :
    ∑ χ ∈ (univ : Finset (Dual A)).erase 0, ‖wave x χ‖ ^ 2 =
      (Fintype.card S : ℝ) * ((Fintype.card A : ℝ) - Fintype.card S) := by
  have he : ∑ χ : Dual A, ‖wave x χ‖ ^ 2 =
      (Fintype.card A : ℝ) * ∑ c, (load x c : ℝ) ^ 2 := by
    simp_rw [regroup]
    exact parseval _
  have key (c : A) : (load x c : ℝ) ^ 2 = load x c := by
    have h : load x c ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro a b
      exact Subtype.ext (hx (a.property.trans b.property.symm))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e <;> simp [e]
  simp_rw [key] at he
  rw [← Nat.cast_sum, total, ← add_sum_erase _ _ (mem_univ (0 : Dual A)), zeroWave,
    Complex.norm_natCast] at he
  linarith only [he]

section
variable [Fintype I]

theorem coverSum {A : Type} [Fintype A] (s : Finset A) (B : I → Finset A)
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (l : ℕ)
    (hc : ∀ a ∈ s, l ≤ #{i | a ∈ B i}) :
    (l : ℝ) * ∑ a ∈ s, w a ≤ ∑ i, ∑ a ∈ B i, w a := by
  rw [mul_sum]
  calc
    _ ≤ ∑ a, ∑ i, if a ∈ B i then w a else 0 := by
      apply le_trans (b := ∑ a ∈ s, ∑ i, if a ∈ B i then w a else 0)
      · refine sum_le_sum fun a ha => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc a ha)) (hw a)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
        sum_nonneg fun i _ => ite_nonneg (hw _) le_rfl
    _ = _ := by rw [sum_comm]; simp [sum_ite_mem]

theorem covering [Nonempty S] (x : S → G) (hx : Function.Injective x)
    (T : I → G →* G) (b : I → ℕ) (h : ∀ i, Spectrum x (T i) (b i))
    (l : ℕ) (hc : ∀ χ : Dual G, χ ≠ 0 → l ≤ #{i | χ ∈ band (T i)}) :
    l * (Fintype.card G - Fintype.card S) ≤ ∑ i, (index (T i) * b i - Fintype.card S) := by
  have he := coverSum (univ.erase (0 : Dual G)) (fun i => band (T i))
    (fun χ => ‖wave x χ‖ ^ 2) (fun _ => sq_nonneg _) l
    (fun χ hχ => hc χ (mem_erase.mp hχ).1)
  have hu := he.trans (sum_le_sum (fun i _ => bandEnergy x (T i) (h i)))
  rw [fullMoment x hx, mul_left_comm, ← mul_sum] at hu
  have hs : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hv := le_of_mul_le_mul_left hu hs
  rw [← Nat.cast_sub (Fintype.card_le_of_injective x hx), ← Nat.cast_mul, ← Nat.cast_sum] at hv
  exact_mod_cast hv

end

theorem maxBound (x : S → G) (T : I → G →* G) (b : I → ℕ)
    (h : ∀ i, Spectrum x (T i) (b i)) (R : ℕ)
    (hc : ∀ χ : Dual G, χ ≠ 0 → ∃ i, χ ∈ band (T i) ∧ index (T i) * b i - Fintype.card S ≤ R) :
    ∀ χ : Dual G, χ ≠ 0 → ‖wave x χ‖ ≤ R := by
  intro χ hχ
  obtain ⟨i,hi,hr⟩ := hc χ hχ
  exact (bandPeak x _ (h i) hi).trans (Nat.cast_le.mpr hr)

end Universal.Spec
