import Mathlib

/-! Uniform moduli grouped by an arbitrary finite record. The second draw
is uniform in the fiber of the first, so the record law is size-biased.
All formulas allow records that are not attained. -/
namespace AffineShiftedStrip.Record
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {H S : Type*} [Fintype H] [DecidableEq S]

def avg (f : H → ℝ) : ℝ := (∑ h, f h) / Fintype.card H

theorem avg_mono {f g : H → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem avg_nonneg {f : H → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun a _ => h a) (by positivity)

theorem avg_add (f g : H → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_mul (t : ℝ) (f : H → ℝ) :
    avg (fun a => t*f a) = t*avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_sum {ι : Type*} [Fintype ι] (f : ι → H → ℝ) :
    avg (fun h => ∑ i, f i h) = ∑ i, avg (f i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

variable (s : H → S)

def fiber (t : S) := univ.filter fun h => s h = t

def mean (f : H → ℝ) (t : S) := (∑ h ∈ fiber s t, f h) / (fiber s t).card

def proj (f : H → ℝ) (h : H) := mean s f (s h)

theorem fiber_pos (h : H) : (0 : ℝ) < (fiber s (s h)).card := by
  exact_mod_cast (card_pos.mpr ⟨h,by simp [fiber]⟩)

theorem mass (f : H → ℝ) (t : S) :
    (fiber s t).card * mean s f t = ∑ h ∈ fiber s t, f h := by
  by_cases e : fiber s t = ∅
  · simp [e]
  exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr e)).ne')

theorem on_record (g : S → ℝ) : proj s (g ∘ s) = g ∘ s := by
  funext h
  have e : ∑ k ∈ fiber s (s h), g (s k) = ∑ _k ∈ fiber s (s h), g (s h) :=
    sum_congr rfl fun k hk => congrArg g (mem_filter.mp hk).2
  simp only [proj,mean,Function.comp_apply,e,sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (fiber_pos s h).ne'

theorem idempotent (f : H → ℝ) : proj s (proj s f) = proj s f :=
  on_record s (mean s f)

section
variable [Fintype S]

theorem record_test (f : H → ℝ) (g : S → ℝ) :
    avg (fun h => proj s f h * g (s h)) = avg (fun h => f h * g (s h)) := by
  unfold avg
  congr 1
  rw [← sum_fiberwise univ s, ← sum_fiberwise univ s (fun h => f h * g (s h))]
  apply sum_congr rfl
  intro t _
  change (∑ h ∈ fiber s t, proj s f h * g (s h)) = ∑ h ∈ fiber s t, f h * g (s h)
  calc
    _ = ∑ _h ∈ fiber s t, mean s f t * g t :=
      sum_congr rfl fun h hh => by rw [proj,(mem_filter.mp hh).2]
    _ = ∑ h ∈ fiber s t, f h * g t := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,mass, sum_mul]
    _ = _ := sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]

theorem orthogonal (f : H → ℝ) (g : S → ℝ) :
    avg (fun h => (f h - proj s f h)*g (s h)) = 0 := by
  have e : ∀ h, (f h - proj s f h)*g (s h) = f h*g (s h) + (-1)*(proj s f h*g (s h)) :=
    fun _ => by ring
  simp only [e,avg_add,avg_mul,record_test]
  ring

theorem preserve (f : H → ℝ) : avg (proj s f) = avg f := by
  simpa only [mul_one] using record_test s f (fun _ => 1)

end

/-- Draw h uniformly, then independently draw k uniformly with s k = s h. -/
def paired (F : H → H → ℝ) := avg fun h => mean s (F h) (s h)

theorem paired_add (F G : H → H → ℝ) :
    paired s (fun h k => F h k + G h k) = paired s F + paired s G := by
  simp only [paired,mean,sum_add_distrib,add_div,avg_add]

section
variable [Fintype S]

theorem second_moment (f : H → ℝ) :
    avg (fun h => (f h)^2) =
      1/2 * paired s (fun h k => (f h - f k)^2) + avg (fun h => (proj s f h)^2) := by
  have e (h : H) : mean s (fun k => (f h - f k)^2) (s h) =
      (f h)^2 + (-2)*(proj s f h * f h) + proj s (fun k => (f k)^2) h := by
    simp only [mean,proj,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have hp := fiber_pos s h
    field_simp
    ring
  have a : avg (fun h => proj s f h * f h) = avg (fun h => (proj s f h)^2) := by
    have ha := record_test s f (mean s f)
    simp only [proj] at ha
    simpa only [proj,sq,mul_comm] using ha.symm
  simp only [paired,e,avg_add,avg_mul,preserve,a]
  ring

def complexProj (f : H → ℂ) (h : H) :=
  Complex.mk (proj s (fun k => (f k).re) h) (proj s (fun k => (f k).im) h)

theorem complex_second_moment (f : H → ℂ) :
    avg (fun h => ‖f h‖^2) =
      1/2 * paired s (fun h k => ‖f h - f k‖^2) +
        avg (fun h => ‖complexProj s f h‖^2) := by
  have e (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  simp only [e,avg_add,paired_add,Complex.sub_re,Complex.sub_im,complexProj]
  linear_combination second_moment s (fun h => (f h).re) + second_moment s (fun h => (f h).im)

theorem contraction (f : H → ℝ) :
    avg (fun h => (proj s f h)^2) ≤ avg (fun h => (f h)^2) := by
  rw [second_moment s f]
  apply le_add_of_nonneg_left
  apply mul_nonneg (by norm_num)
  exact avg_nonneg fun _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end

theorem bound {f : H → ℝ} {B : ℝ} (hb : ∀ h, |f h| ≤ B) (h : H) :
    |proj s f h| ≤ B := by
  rw [proj,mean,abs_div,abs_of_nonneg (fiber_pos s h).le,div_le_iff₀ (fiber_pos s h),mul_comm B]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s := fiber s (s h)) (fun k _ => hb k)).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem interpolate {f : H → ℝ} {A B : ℝ} (hb : ∀ h, |f h| ≤ B) (hB : 0 ≤ B)
    (ha : avg (fun h => |proj s f h|) ≤ A) :
    avg (fun h => (proj s f h)^2) ≤ B*A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hB)
  rw [← avg_mul]
  apply avg_mono
  intro h
  simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right (bound s hb h) (abs_nonneg (proj s f h))

end
end AffineShiftedStrip.Record
