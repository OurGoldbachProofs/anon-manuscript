import KneserPoulsenHigherLiftSystems.KphPower
import Mathlib.Analysis.InnerProductSpace.ProdL2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Boundary

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def site (u v : ℝ) (p : E) (q : F) : WithLp 2 (E × F) := WithLp.toLp 2 (u • p,v • q)
def test (u v : ℝ) (A : E) (B : F) : WithLp 2 (E × F) := WithLp.toLp 2 ((v^2/u) • A,v • B)
def linear (p A : E) (q B : F) := ‖B-q‖^2 - ‖p‖^2 - 2*inner ℝ A p

/-- A common power level gives a fixed diagram after anisotropic rescaling. -/
theorem factor {u v c w : ℝ} (hu : 0 < u) (hv : u^2+v^2 = 1)
    (p A : E) (q B : F) (h : ‖p‖^2 - w = c) :
    power (site u v p q) w (test u v A B) =
      c + ‖A‖^2 * (v^2)^2 / (1-v^2) + v^2 * linear p A q B := by
  rw [power,WithLp.prod_norm_sq_eq_of_L2,← h,show 1-v^2 = u^2 by linarith]
  simp only [site,test,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
    ← smul_sub]
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,linear]
  field_simp
  linear_combination u^2 * ‖p‖^2 * hv

theorem diagram {u v c w w' : ℝ} (hu : 0 < u) (hv : u^2+v^2 = 1) (ht : 0 < v)
    (p p' A : E) (q q' B : F) (h : ‖p‖^2 - w = c) (h' : ‖p'‖^2 - w' = c) :
    power (site u v p q) w (test u v A B) ≤ power (site u v p' q') w' (test u v A B) ↔
    linear p A q B ≤ linear p' A q' B := by
  rw [factor hu hv p A q B h,factor hu hv p' A q' B h',add_le_add_iff_left,
    mul_le_mul_iff_right₀ (sq_pos_of_pos ht)]

theorem center_change {ι : Type*} (o : ι) (p : ι → E) (w : ι → ℝ) {c d : E} {b : ℝ}
    (h : ∀ i, power (p i) (w i) c = b) :
    (∃ b', ∀ i, power (p i) (w i) d = b') ↔
      ∀ i, inner ℝ (d-c) (p i-p o) = 0 := by
  have he (i : ι) :
      power (p i) (w i) d - power (p o) (w o) d =
        -2 * inner ℝ (d-c) (p i-p o) := by
    have hi := power_plane (p o) (p i) c (w o) (w i)
    have hj := power_plane (p o) (p i) d (w o) (w i)
    rw [h,h] at hi
    rw [inner_sub_left]
    linarith only [hi,hj]
  constructor
  · rintro ⟨b',hb⟩ i
    have hi := he i
    rw [hb,hb] at hi
    linarith
  intro hh
  exact ⟨_,fun i => sub_eq_zero.mp (by rw [he,hh,mul_zero])⟩

end Boundary

end KneserPoulsenHigherLiftSystems
