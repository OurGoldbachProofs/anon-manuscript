import ZariskiCancellationCharZeroDimThree.ZczTInduction
import ZariskiCancellationCharZeroDimThree.ZczDRegular
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k]

def dil (u : kˣ) : R k →ₐ[k] R k :=
  mkR k (algebraMap k _ (u:k) * P k) (algebraMap k _ (↑(u⁻¹):k) * X k)
    (Y k) ((algebraMap k _ (u:k))^2 * Z k) (T k) (by
      have h : algebraMap k (R k) (u:k) * algebraMap k (R k) (↑(u⁻¹):k) = 1 :=
        Danielewski.scalar_inverse _ u
      calc
        _ = (algebraMap k (R k) (u:k) * algebraMap k (R k) (↑(u⁻¹):k))^2 *
            (X k^2 * Z k) := by ring
        _ = Y k^2 + T k^3 + (algebraMap k (R k) (u:k) *
            algebraMap k (R k) (↑(u⁻¹):k)) * (P k * X k) := by rw [h, one_pow, one_mul, one_mul, relR]
        _ = _ := by ring)

@[simp] theorem dil_P (u : kˣ) : dil u (P k) = algebraMap k _ (u:k) * P k := by simp [dil]
@[simp] theorem dil_X (u : kˣ) : dil u (X k) = algebraMap k _ (↑(u⁻¹):k) * X k := by simp [dil]
@[simp] theorem dil_Y (u : kˣ) : dil u (Y k) = Y k := by simp [dil]
@[simp] theorem dil_Z (u : kˣ) : dil u (Z k) = (algebraMap k _ (u:k))^2 * Z k := by simp [dil]
@[simp] theorem dil_T (u : kˣ) : dil u (T k) = T k := by simp [dil]

def negB (k : Type) [Field k] : B k →ₐ[k] B k :=
  mkB k (-x k) (y k) (z k) (t k) (by rw [← relB k]; ring)

theorem spec_neg : (spec k).comp (dil (-1 : kˣ)) = (negB k).comp (spec k) := by
  apply extR k <;> simp [negB] <;> ring

theorem neg_dvd (b : B k) : x k ∣ negB k b - b := by
  refine inductionB k (fun a => x k ∣ negB k a - a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ b
  · intro c
    simp
  · simp only [negB, mkB_x]
    exact ⟨-2,by ring⟩
  · simp [negB]
  · simp [negB]
  · simp [negB]
  · intro a b ha hb
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  · intro a b ha hb
    rw [map_mul, show negB k a * negB k b - a * b =
      (negB k a - a) * negB k b + a * (negB k b - b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

theorem odd_dvd [CharZero k] {b : R k} (h : dil (-1 : kˣ) b = -b) :
    x k ∣ spec k b := by
  have hv := neg_dvd (spec k b)
  rw [← AlgHom.comp_apply, ← spec_neg, AlgHom.comp_apply, h, map_neg] at hv
  have c : algebraMap k (B k) ((2:k)⁻¹) * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (B k)) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  convert dvd_mul_of_dvd_left hv (-algebraMap k (B k) ((2:k)⁻¹)) using 1
  calc
    _ = algebraMap k (B k) ((2:k)⁻¹) * 2 * spec k b := by rw [c, one_mul]
    _ = _ := by ring

end

end ZariskiCancellationCharZeroDimThree.Rees
