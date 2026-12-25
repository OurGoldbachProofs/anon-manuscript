import PoissonMaster.SchurParent
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def K₀ (a : ℝ → ℝ) (y : ℝ) := y * mult y + (1-y)*a y/2
def K₁ (y : ℝ) := 879/400 - (9/5)*(1-y)

theorem reciprocal_rates {a : ℝ → ℝ} (h : Admissible a) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    K₀ a y / y * q a y = 1 ∧ 100/47 ≤ K₀ a y / y ∧ 100/47 ≤ K₁ y / y := by
  obtain ⟨hy,hy'⟩ := hy
  have he : K₀ a y / y = mult y + (1-y)*a y/(2*y) := by
    unfold K₀; field_simp
  have hm := mult_pos hy.le hy'.le
  have ha := h.pos y ⟨hy,hy'⟩
  have hv : 0 < 1-y := by linarith
  have hd : 100/47 < mult y + (1-y)*a y/(2*y) := lt_add_of_lt_of_nonneg hm (by positivity)
  rw [he]
  refine ⟨?_,hd.le,?_⟩
  · unfold q
    exact mul_one_div_cancel (by linarith)
  · rw [le_div_iff₀ hy]
    unfold K₁
    linarith

def correction (z x c C : ℝ) := 2*x*c + 2*(x*C-z*c)*x*(100/47)

/-- A form of the two Young estimates in which the term linear in the
mean-zero child component will vanish upon integration. -/
theorem split_young {u v z : ℝ} (hu : 100/47 ≤ u) (hv : 100/47 ≤ v) (hz : u*z = 1)
    (c C x t k : ℝ) :
    2*x*((c+t)*(C+k)) ≤ z*c^2 + 2*c*z*t + 47/100*t^2 +
      x^2*u*C^2 + x^2*v*k^2 + correction z x c C*k := by
  let T := x*C-z*c
  have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg T)
  have h₂ := mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (x*k))
  have h₃ := sq_nonneg (47/100*t-T-x*k)
  have h₄ := congrArg (fun w => w * (2*x*C*c-z*c^2)) hz
  unfold correction
  unfold T at h₁ h₃
  linarith only [h₁,h₂,h₃,h₄]

theorem shift_integrable {g : ℝ → ℝ} {r x : ℝ} (hg : IntervalIntegrable g volume (-r) r)
    (hx : 0 ≤ x) (hy : x ≤ r) :
    IntervalIntegrable (fun t => (g (t+x)+g (t-x))/2) volume (-(r-x)) (r-x) := by
  have hrr : -r ≤ r := by linarith
  have hab : -(r-x) ≤ r-x := by linarith
  have hplus : IntervalIntegrable (fun t => g (t+x)) volume (-(r-x)) (r-x) :=
    (hg.comp_add_right x).mono_set (by
      rw [uIcc_of_le hab,uIcc_of_le (show -r-x ≤ r-x by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hminus : IntervalIntegrable (fun t => g (t-x)) volume (-(r-x)) (r-x) :=
    (hg.comp_sub_right x).mono_set (by
      rw [uIcc_of_le hab,uIcc_of_le (show -r+x ≤ r+x by linarith)]
      exact Icc_subset_Icc (by linarith) (by linarith))
  exact (hplus.add hminus).div_const _

def transport (g : ℝ → ℝ) (x t : ℝ) := (g (t+x) + g (t-x))/2

def edgeValue (r c C : ℝ) (g k : ℝ → ℝ) (x : ℝ) :=
  x * ∫ t in -(r-x)..(r-x), (c+transport g x t)*(C+k t)

def childCharge (a : ℝ → ℝ) (y C : ℝ) (k : ℝ → ℝ) :=
  K₀ a y * ((1-y)*C^2) + K₁ y * energy (1-y) k

theorem averaged_young {u v z : ℝ} (hu : 100/47 ≤ u) (hv : 100/47 ≤ v) (hz : u*z = 1)
    (c C x : ℝ) (g k : ℝ → ℝ) (t : ℝ) :
    2*x*((c+transport g x t)*(C+k t)) ≤
      (z*c^2+x^2*u*C^2) + (2*c*z)*transport g x t +
      47/100 * transport (fun u => g u ^ 2) x t +
      (x^2*v)*(k t)^2 + correction z x c C * k t := by
  unfold transport
  linarith only [split_young hu hv hz c C x (g (t+x)) (k t),
    split_young hu hv hz c C x (g (t-x)) (k t)]

theorem edge_bound {a g k : ℝ → ℝ} {s r x : ℝ} (h : Admissible a)
    (hs : 0 ≤ s) (he : r = 1-s) (hx : x ∈ Ioo 0 r)
    (hg : IntervalIntegrable g volume (-r) r)
    (hgs : IntervalIntegrable (fun t => g t ^ 2) volume (-r) r)
    (hk : IntervalIntegrable k volume (-(r-x)) (r-x))
    (hks : IntervalIntegrable (fun t => k t ^ 2) volume (-(r-x)) (r-x))
    (hz : (∫ t in -(r-x)..(r-x), k t) = 0) (c C : ℝ)
    (hprod : IntervalIntegrable (fun t => (c+transport g x t)*(C+k t)) volume (-(r-x)) (r-x)) :
    edgeValue r c C g k x ≤ parentRate r c g (localWeight a s) x +
      x^2/(s+x) * childCharge a (s+x) C k := by
  obtain ⟨h₀,h₁⟩ := hx
  have hy : s+x ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hd : -(r-x) ≤ r-x := by linarith
  let u := K₀ a (s+x)/(s+x)
  let v := K₁ (s+x)/(s+x)
  let z := q a (s+x)
  obtain ⟨huz,hu,hv⟩ := reciprocal_rates h hy
  have ht : IntervalIntegrable (transport g x) volume (-(r-x)) (r-x) :=
    shift_integrable hg h₀.le h₁.le
  have ht' : IntervalIntegrable (transport (fun t => g t ^ 2) x) volume (-(r-x)) (r-x) :=
    shift_integrable hgs h₀.le h₁.le
  have hi := (intervalIntegrable_const (c := z*c^2+x^2*u*C^2)).add (ht.const_mul (2*c*z))
  have hj := hi.add (ht'.const_mul (47/100))
  have hl := hj.add (hks.const_mul (x^2*v))
  have hmono := intervalIntegral.integral_mono_on hd (hprod.const_mul (2*x))
    (hl.add (hk.const_mul (correction z x c C))) (fun t _ => averaged_young hu hv huz c C x g k t)
  have hmean : (∫ t in -(r-x)..(r-x), transport g x t) = 2*shiftedMean r g x := by
    rw [shiftedMean_eq hg h₀.le h₁.le]
    unfold transport
    ring
  have hmean' : (∫ t in -(r-x)..(r-x), transport (fun t => g t ^2) x t) =
      2*shiftedMean r (fun t => g t ^2) x := by
    rw [shiftedMean_eq hgs h₀.le h₁.le]
    unfold transport
    ring
  rw [intervalIntegral.integral_add hl (hk.const_mul _),
    intervalIntegral.integral_add hj (hks.const_mul _),
    intervalIntegral.integral_add hi (ht'.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (ht.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  simp only [intervalIntegral.integral_const_mul,hmean,hmean',hz,mul_zero,add_zero] at hmono
  unfold edgeValue parentRate localWeight childCharge energy
  rw [show 1-(s+x) = r-x by linarith]
  unfold z u v at hmono
  simp only [div_eq_mul_inv] at hmono ⊢
  linarith only [hmono]

end PoissonMaster.Schur
