import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HeightBasis

def onCurve (P : ℚ × ℚ) : Prop :=
  P.2^2+P.1*P.2+P.2 = P.1^3-164672628*P.1+809775865822

theorem points :
    onCurve (21479,-2690697) ∧ onCurve (6338,140670) ∧
    onCurve (10328,453885) ∧ onCurve (8501,-159987) ∧
    onCurve (-7361,1277687) ∧ onCurve (173591/25,3790299/125) ∧
    onCurve (31223/4,-31227/8) := by norm_num [onCurve]

theorem translated (P : ℚ × ℚ) (h : onCurve P) :
    (4*(2*P.2+P.1+1))^2 =
    (4*P.1-31223)^3+93670*(4*P.1-31223)^2+289927593*(4*P.1-31223) := by
  unfold onCurve at h
  linear_combination 64*h

theorem radius (d : Fin 6 → ℝ) (x : Fin 6 → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, |x i| ≤ 1/2)
    (h : ∑ i, d i < 31/5) : ∑ i, d i * (x i)^2 < 31/20 := by
  have h1 (i : Fin 6) : (x i)^2 ≤ 1/4 := by
    rw [← sq_abs]
    nlinarith only [abs_nonneg (x i),hx i]
  have h2 := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hd i))
  rw [← Finset.sum_mul] at h2
  linarith only [h,h2]

theorem saturate {G : Type} [AddCommGroup G] (H : AddSubgroup G) (ht : G → ℝ)
    (rounding : ∀ p, ∃ q ∈ H, ht (p-q) < 31/20)
    (enumeration : ∀ r, ht r < 31/20 → r ∈ H) : H = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy,h⟩ := rounding x
  simpa using H.add_mem (enumeration _ h) hy

theorem support (x y m : ℤ) (h : m ∣ x-y) (s : ℤ) :
    m ∣ x*s^2-y*s^2 := by rw [← sub_mul]; exact dvd_mul_of_dvd_left h _

theorem aBudget (w : ℚ) (hw : w ≤ 1/4) :
    w/2/(13/10)^2 + w/2 * (3 / (5/2)) < 1/4 := by norm_num; linarith

theorem planeBudget : (1:ℚ)/8 * (17/10)^2/7 < (69/100)/(3*(22/7)) ∧
    (1:ℚ)/8 * (17/10)*(34/10)/20 < (69/100)/(3*(22/7)) ∧
    (1:ℚ)/8 * 16*(5/2)^2/275 < (69/100)/(3*(22/7)) := by norm_num

end HeightBasis
#print axioms HeightBasis.points
#print axioms HeightBasis.translated
#print axioms HeightBasis.radius
#print axioms HeightBasis.saturate
#print axioms HeightBasis.support
#print axioms HeightBasis.aBudget
#print axioms HeightBasis.planeBudget
