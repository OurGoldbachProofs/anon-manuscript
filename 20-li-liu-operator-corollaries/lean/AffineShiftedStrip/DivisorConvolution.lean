import AffineShiftedStrip.VaughanAndExponents

namespace AffineShiftedStrip
open Filter MvPowerSeries
noncomputable section
set_option maxHeartbeats 1000000

/-! An index is a finite-support vector of prime multiplicities. There is no
finite-support restriction on the arithmetic functions. -/
namespace Divisor
variable {ι : Type*}
abbrev Index (ι : Type*) := ι →₀ ℕ
abbrev Arithmetic (ι : Type*) := MvPowerSeries ι ℝ

def short (d : Index ι →+ ℕ) (U : ℕ) (f : Arithmetic ι) : Arithmetic ι :=
  fun i => if d i ≤ U then coeff i f else 0

theorem convolution [DecidableEq ι] (x : Index ι) (f g : Arithmetic ι) :
    coeff x (f*g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x,
      coeff p.1 f * coeff p.2 g := coeff_mul _ _ _

theorem vaughan (d : Index ι →+ ℕ) (x : Index ι) (U : ℕ) (hx : U < d x)
    (μ R Λ L : Arithmetic ι) (inv : μ * R = 1) (logarithm : R * Λ = L) :
    let ms := short d U μ
    let ml := μ - ms
    let ls := short d U Λ
    let ll := Λ - ls
    coeff x Λ = coeff x (ms * L - ms * R * ls + ml * R * ll) ∧
      μ = 2 * ms - ms * ms * R + ml * ml * R := by
  intro ms ml ls ll
  have hm : ms + ml = μ := add_sub_cancel _ _
  have hl : ls + ll = Λ := add_sub_cancel _ _
  have hinv : (ms + ml)*R = 1 := by rwa [hm]
  have hls : coeff x ls = 0 := ite_eq_right (not_le.mpr hx)
  have h₁ := vaughanLambda ms ml R ls ll hinv (coeff x).toAddMonoidHom hls
  have h₂ := vaughanMobius ms ml R hinv
  rw [hl,logarithm] at h₁
  rw [hm] at h₂
  exact ⟨h₁,h₂⟩
end Divisor

def smoothCut (n : ℕ) := ⌊(n:ℝ)^(3/5:ℝ)⌋₊

theorem schedule :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 9*n ≤ 20*r → 20*r ≤ 11*n →
      (smoothCut n : ℝ) ≤ (n:ℝ)^(3/5:ℝ) ∧
      (n:ℝ)^(3/5:ℝ) < (smoothCut n:ℝ)+1 ∧
      (smoothCut n:ℝ) ≤ (n:ℝ)^(4/5:ℝ)/8 ∧
      2*(↑(n/8:ℕ):ℝ)+2*↑(n/32:ℕ)+(n:ℝ)^(4/5:ℝ) < r ∧
      (n:ℝ)/100 < ↑(n/8:ℕ)/6 ∧ (n:ℝ)/300 < (n:ℝ)/100 := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 8), eventually_ge_atTop 100] with n hn hn'
  intro r h₁ h₂
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change 8 ≤ (n:ℝ)^(1/5:ℝ) at hn
  have h3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ)^(3/5:ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ)^(4/5:ℝ) by positivity)
  rw [← Real.rpow_add hn0, show (3/5:ℝ)+1/5 = 4/5 by norm_num] at h3
  rw [← Real.rpow_add hn0, show (4/5:ℝ)+1/5 = 1 by norm_num, Real.rpow_one] at h4
  have hl : (smoothCut n : ℝ) ≤ (n:ℝ)^(3/5:ℝ) := Nat.floor_le (by positivity)
  have hi : 8*(2*↑(n/8:ℕ)+2*↑(n/32:ℕ))+(n:ℝ) < 8*r := by
    exact_mod_cast (show 8*(2*(n/8)+2*(n/32))+n < 8*r by omega)
  have hu : (6:ℝ)*n < 100*↑(n/8:ℕ) := by
    exact_mod_cast (show 6*n < 100*(n/8) by omega)
  refine ⟨hl,Nat.lt_floor_add_one _,by linarith,by linarith,by linarith,by linarith⟩

theorem restrictedCounterexample :
    IsGreatest (corner (3/10) 3 '' Set.Ici 3) (-(3/20)) ∧
      peak (3/10) 3 = -(1/10) := by
  have h := constrainedMaximum (3/10) 3 (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h,by norm_num [peak]⟩

end
end AffineShiftedStrip
