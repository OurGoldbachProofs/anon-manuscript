import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.Restrictions

def cubic (x y z : ℤ) : ℤ := x^3+2*y^3+4*z^3-6*x*y*z

theorem product_norm (x y z u v w : ℤ) :
    cubic (x*u+2*y*w+2*z*v) (x*v+y*u+2*z*w) (x*w+y*v+z*u) =
    cubic x y z * cubic u v w := by
  unfold cubic
  ring

theorem plane_norm (x y z u v w : ℤ) (h : x*w+y*v+z*u=0) :
    (x*u+2*y*w+2*z*v)^3+2*(x*v+y*u+2*z*w)^3 = cubic x y z * cubic u v w := by
  simpa [h, cubic] using product_norm x y z u v w

theorem cross_planes (a b c d e f : ℤ) :
    a*(b*f-c*e)+b*(c*d-a*f)+c*(a*e-b*d) = 0 ∧
    d*(b*f-c*e)+e*(c*d-a*f)+f*(a*e-b*d) = 0 := by
  constructor <;> ring

theorem scaled_norm (x y z k : ℤ) :
    cubic (k*x) (k*y) (k*z) = k^3*cubic x y z := by
  unfold cubic
  ring

theorem plane_scale (x y z k : ℤ) (h : Squarefree (cubic (k*x) (k*y) (k*z))) :
    IsUnit k := by
  apply h
  rw [scaled_norm]
  exact ⟨k*cubic x y z, by ring⟩

theorem gaussian_square (x y u v b : ℤ) (h : x*u-y*v = b^2) :
    b^4 + (x*v+y*u)^2 = (x^2+y^2)*(u^2+v^2) := by
  linear_combination -(x*u-y*v+b^2)*h

theorem spin_alignment (x y : ℤ) (h : x*y = 1) :
    (x*y)^4 = 1 ∧ x*y = |x*y| := by simp [h]

theorem cubic_repeat :
    cubic 1 9 0 = 1459 ∧ cubic 11 4 0 = 1459 ∧ Nat.Prime 1459 := by
  norm_num [cubic]

theorem cubic_lift (y : ℤ) : (1 : ℤ)^3 + 2*(5*y)^3 ≡ 1 [ZMOD 125] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-2*y^3, by ring⟩

theorem root_unique : ∀ x : Fin 125, (x.val^3 % 125 = 1 ↔ x.val = 1) := by
  decide +kernel

theorem cube_excess : 25^2 = 5*(125 : ℕ) ∧ 125 < (25 : ℕ)^2 := by decide

theorem energies :
    (9923/128 : ℚ) - 239/16 = 8011/128 ∧ 5*(239/16 : ℚ) < 9923/128 := by
  norm_num

theorem one_layer_le {ι : Type} (S : Finset ι) (f : ι → ℚ) (j : ι) (hj : j ∈ S) :
    f j ^ 2 ≤ ∑ i ∈ S, f i ^ 2 :=
  Finset.single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg (f i)) hj

theorem sparse_change {ι : Type} (S : Finset ι) (f g : ι → ℂ)
    (h : ∀ i ∈ S, ‖f i‖ ≤ 1) (h' : ∀ i ∈ S, ‖g i‖ ≤ 1) :
    ‖(∑ i ∈ S, f i) - ∑ i ∈ S, g i‖ ≤ 2 * S.card := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ‖f i - g i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (norm_sub_le _ _).trans (by linarith [h i hi, h' i hi])
    _ = _ := by simp [mul_comm]

theorem sign_flip (x : ℤ) : |(|x|)| = |x| ∧ 0 ≤ |x| := ⟨abs_abs x,abs_nonneg x⟩

theorem integer_floor (n : ℤ) (m : ℚ) (h : m ≤ 1/2) :
    m ≤ |(n : ℚ)-m| := by
  rcases le_or_gt n 0 with hn|hn
  · have he : (n : ℚ) ≤ 0 := by exact_mod_cast hn
    linarith [neg_le_abs ((n : ℚ)-m)]
  · have hn' : 1 ≤ n := by omega
    have he : (1 : ℚ) ≤ n := by exact_mod_cast hn'
    linarith [le_abs_self ((n : ℚ)-m)]

theorem partitions (a b c : ℤ) :
    (a-a=0) ∧ (b-3*b+2*b=0) ∧ (c-6*c+3*c+8*c-6*c=0) := by
  exact ⟨by ring,by ring,by ring⟩

theorem four_labels (h t : ℚ) (small : 0 < h) (large : 100*h ≤ t) :
    1/4+h < 1/4+t ∧ 1/2-t < 2*(1/4-h) ∧ 3/4-t/2 < 3*(1/4-h) := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem centered_bias (x p : ℚ) (hp : 2 < p) (hx : 0 < x) :
    0 < x/(p-1)*(1-1/(p-1)) := by
  have h : 0 < p-1 := by linarith
  exact mul_pos (div_pos hx h) (sub_pos.mpr ((div_lt_iff₀ h).mpr (by linarith)))

/-- Dividing the normal first really can change the residue test. -/
theorem division_required :
    5 ∣ cubic 5 0 0 - 2*5^3 ∧ ¬ (5 ∣ cubic 1 0 0 - 2) := by
  norm_num [cubic]

theorem aligned_sum {ι : Type} (S : Finset ι) (s t : ι → ℤ)
    (hit : ∀ i ∈ S, s i * t i = 1) :
    (∑ i ∈ S, s i * t i) = S.card ∧
    (∑ i ∈ S, (s i * t i)^4) = S.card := by
  constructor
  · calc
      _ = ∑ _ ∈ S, (1 : ℤ) := Finset.sum_congr rfl hit
      _ = _ := by simp
  · calc
      _ = ∑ _ ∈ S, (1 : ℤ) := Finset.sum_congr rfl
          (fun i hi => by rw [hit i hi, one_pow])
      _ = _ := by simp

theorem preserved_magnitude {ι : Type} (S : Finset ι) (f : ι → ℤ)
    (bad : ι → Prop) [DecidablePred bad] :
    ∑ i ∈ S, |if bad i then |f i| else f i| = ∑ i ∈ S, |f i| := by
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

end ThinPrimeBV.Restrictions
