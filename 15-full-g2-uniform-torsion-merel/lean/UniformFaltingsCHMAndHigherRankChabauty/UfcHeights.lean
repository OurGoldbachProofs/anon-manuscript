import UniformFaltingsCHMAndHigherRankChabauty.UfcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

noncomputable section

variable {C : Curve}

theorem threeFibers (B : BelyiData C) : B.ram + B.support = 3 * B.degree := by
  unfold BelyiData.ram BelyiData.support
  rw [← Finset.sum_add_distrib]
  have ht (i : Fin 3) : (∑ j, (B.index i j - 1)) + B.size i = B.degree := by
    have hh : B.size i = ∑ _j : Fin (B.size i), 1 := by simp
    conv_lhs => rhs; rw [hh]
    rw [← Finset.sum_add_distrib, ← B.fibers i]
    exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (B.indexPos i j))
  simp_rw [ht]
  simp

theorem supportDeficit {g : ℕ} {B : BelyiData C} (h : Belyi C g B) :
    B.support + 2*g = B.degree + 2 := by
  unfold Belyi at h
  have := threeFibers B
  omega

def tolerance (g d : ℕ) : ℝ := (g - 1 : ℝ) / (2*d)

def effectiveHeight (g : ℕ) (B : BelyiData C) (L : LineData C) : ℝ :=
  let ε := tolerance g B.degree
  max B.exceptional (((1-ε) * B.heightLoss + B.radicalLoss +
    Real.log C.delta + L.error ε) / (g - 1 : ℝ))

theorem heightCeiling {g : ℕ} {B : BelyiData C} {L : LineData C} {H : C.Point → ℝ}
    (hg : 2 ≤ g) (hb : Belyi C g B) (hv : EffectiveVojta C L)
    (hc : HeightComparison C g B H L) (P : C.Point) : H P ≤ effectiveHeight g B L := by
  let ε := tolerance g B.degree
  have hd0 := B.pos
  have hd : (0 : ℝ) < B.degree := by exact_mod_cast hd0
  have ht : (B.support : ℝ) + 2*g = B.degree + 2 := by exact_mod_cast supportDeficit hb
  have hs : (0 : ℝ) ≤ B.support := by positivity
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : (0 : ℝ) < g - 1 := by linarith
  have hp : 0 < ε := div_pos hg1 (by positivity)
  have hl : ε < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*B.degree)).mpr (by linarith)
  have he : ε*(2*B.degree) = g - 1 := div_mul_cancel₀ _ (by positivity)
  have h := hc P
  unfold effectiveHeight
  cases hi : B.image P with
  | none =>
    exact le_max_of_le_left (by simpa [hi] using h)
  | some t =>
    rw [hi] at h
    by_cases h0 : t = 0 ∨ t = 1
    · exact le_max_of_le_left (h.1 h0)
    push Not at h0
    obtain ⟨h1,h3⟩ := h.2 h0.1 h0.2
    have hv' := hv ε hp hl t h0.1 h0.2
    apply le_max_of_le_right
    apply (le_div_iff₀ hg1).mpr
    have hm := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl.le)
    change H P * (g - 1 : ℝ) ≤ (1-ε)*B.heightLoss + B.radicalLoss +
      Real.log C.delta + L.error ε
    linarith only [hm,hv',h3,congrArg (fun x : ℝ => x * H P) ht,
      congrArg (fun x : ℝ => x * H P) he]

end

end Ufc
