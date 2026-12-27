module
public import EffectiveRothLehmerAndPisot.TraceLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Polynomial
open scoped ComplexConjugate

lemma quad_split {a : ℝ} {u v : ℂ} (hs : u+v = a) (hp : u*v = 1) :
    quad a = (X-C u)*(X-C v) := by
  unfold quad
  rw [← hs, map_add]
  have he : C u * C v = 1 := by rw [← map_mul, hp, map_one]
  linear_combination -he

lemma quad_inside {a : ℝ} (hl : -2 < a) (hu : a < 2) :
    (quad a).mahlerMeasure = 1 := by
  let z : ℂ := ⟨a/2, Real.sqrt (1 - (a/2)^2)⟩
  have hn : Complex.normSq z = 1 := by
    rw [show z = _ by rfl, Complex.normSq_mk, ← sq (Real.sqrt _),
      Real.sq_sqrt (by nlinarith only [hl,hu])]
    ring
  have hu' : z + conj z = (a:ℂ) := by
    rw [Complex.add_conj]
    change (↑(2 * (a/2)):ℂ) = ↑a
    push_cast
    ring
  have hp : z * conj z = 1 := by rw [Complex.mul_conj, hn, Complex.ofReal_one]
  have hz : ‖z‖ ≤ 1 := by nlinarith only [Complex.sq_norm z, hn]
  rw [quad_split hu' hp, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
    Complex.norm_conj, max_eq_left hz, one_mul]

lemma quad_outside {r : ℝ} (hr : 1 < r) :
    (quad (r+r⁻¹)).mahlerMeasure = r ∧ (quad (r+r⁻¹)).eval (r:ℂ) = 0 := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hp : (r:ℂ) * (↑(r⁻¹ : ℝ):ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hr₀.ne'
  rw [quad_split (by push_cast; rfl) hp]
  constructor
  · rw [mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₀, abs_of_pos (by positivity),
      max_eq_right hr.le, max_eq_left (inv_le_one_of_one_le₀ hr.le), mul_one]
  · simp

set_option maxHeartbeats 1300000 in
theorem salem_interval : ∃ r : ℝ, 11762808182/10^10 < r ∧ r < 11762808183/10^10 ∧
    salemTen.mapMahlerMeasure (algebraMap ℤ ℂ) = r ∧ aeval (r:ℂ) salemTen = 0 := by
  have cont : Continuous traceValue := by unfold traceValue; fun_prop
  obtain ⟨a, ⟨al,au⟩, ha⟩ := intermediate_value_Ioo (a := -2) (b := -9/5)
    (by norm_num) cont.continuousOn (show 0 ∈ _ by constructor <;> norm_num [traceValue])
  obtain ⟨b, ⟨bl,bu⟩, hb⟩ := intermediate_value_Ioo' (a := -9/5) (b := -7/5)
    (by norm_num) cont.continuousOn (show 0 ∈ _ by constructor <;> norm_num [traceValue])
  obtain ⟨c, ⟨cl,cu⟩, hc⟩ := intermediate_value_Ioo (a := -7/5) (b := -1/2)
    (by norm_num) cont.continuousOn (show 0 ∈ _ by constructor <;> norm_num [traceValue])
  obtain ⟨d, ⟨dl,du⟩, hd⟩ := intermediate_value_Ioo' (a := -1/2) (b := 1)
    (by norm_num) cont.continuousOn (show 0 ∈ _ by constructor <;> norm_num [traceValue])
  obtain ⟨r, ⟨rl,ru⟩, hr⟩ := intermediate_value_Ioo
    (f := fun t : ℝ => traceValue (t+t⁻¹))
    (a := 11762808182/10^10) (b := 11762808183/10^10) (by norm_num)
    (cont.comp_continuousOn (continuousOn_id.add (continuousOn_id.inv₀
      (fun x hx => ne_of_gt ((by norm_num : (0:ℝ) < 11762808182/10^10).trans_le hx.1)))))
    (show 0 ∈ _ by constructor <;> norm_num [traceValue])
  have h1 : 1 < r := by linarith
  have h2 : d < r+r⁻¹ := by linarith [show 0 < r⁻¹ by positivity]
  have h := trace_lift (trace_factor (au.trans bl) (bu.trans cl) (cu.trans dl) h2 ha hb hc hd hr)
  refine ⟨r,rl,ru,?_,?_⟩
  · rw [mapMahlerMeasure_eq, h, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_mul, quad_inside al (by linarith), quad_inside (a := b) (by linarith) (by linarith),
      quad_inside (a := c) (by linarith) (by linarith), quad_inside (a := d) (by linarith) (by linarith),
      (quad_outside h1).1]
    ring
  · rw [← eval_map_algebraMap,h,eval_mul,(quad_outside h1).2,mul_zero]

#print axioms quad_split
#print axioms quad_inside
#print axioms quad_outside
#print axioms salem_interval

end EffectiveRothLehmerAndPisot
