import TwistCompatibility.Genus2.MumfordV6.Criterion

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open PadicGeneral PadicGeneral.Mumford Elliptic.Odd
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {t a w : ℚ_[p]} {x : Ext t}

theorem scalar_square (hp : p ≠ 2) (ht : ¬ IsSquare t) (ha : a ≠ 0) :
    IsSquare (algebraMap ℚ_[p] (Ext t) a) ↔ cl a = 0 ∨ cl a = cl t := by
  constructor
  · rintro ⟨y,hy⟩
    have hv := congrArg QuadraticAlgebra.im hy
    have hu := congrArg QuadraticAlgebra.re hy
    change 0 = y.re*y.im+y.im*y.re+0*y.im*y.im at hv
    change a = y.re*y.re+t*y.im*y.im at hu
    rw [show y.re*y.im+y.im*y.re+0*y.im*y.im = 2*y.re*y.im by ring] at hv
    rcases mul_eq_zero.mp hv.symm with h|h
    · have hz := (mul_eq_zero.mp h).resolve_left (by norm_num)
      rw [hz,zero_mul,zero_add,mul_assoc,← pow_two] at hu
      have hn : y.im ≠ 0 := by intro he; simp [he,ha] at hu
      exact .inr ((Elliptic.Odd.same_class hp ha (center ht)).mpr ⟨_,hn,hu⟩)
    rw [h,mul_zero,add_zero] at hu
    exact .inl (cl_square ha ⟨_,hu⟩)
  rintro (h|h)
  · exact IsSquare.map _ ((square_iff hp ha).mpr h)
  obtain ⟨b,_,hb⟩ := (Elliptic.Odd.same_class hp ha (center ht)).mp h
  refine ⟨⟨0,b⟩,?_⟩
  apply QuadraticAlgebra.ext
  · change a = 0*0+t*b*b
    rw [hb]; ring
  change 0 = (0:ℚ_[p])*b+b*0+0*b*b
  ring

theorem norm_square (hx : x.norm ≠ 0) (hs : IsSquare x) : cl x.norm = 0 :=
  cl_square hx (IsSquare.map _ hs)

theorem parity (a : ℚ_[p]) : (cl a).1 = 0 ↔ 2 ∣ a.valuation := by
  change (a.valuation : ZMod 2) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem same_val {b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (he : ‖a‖ = ‖b‖) :
    a.valuation = b.valuation := le_antisymm (depth_le ha hb he.ge) (depth_le hb ha he.le)

/-- No cancellation case remains for this test, since the norm formula
is exact even where the two terms have the same size. -/
theorem norm_depth (hp : p ≠ 2) (ht : ¬ IsSquare t) (hx : x.norm ≠ 0) :
    x.norm.valuation = 2*x.re.valuation ∨ x.norm.valuation = t.valuation+2*x.im.valuation := by
  have he := norm_exact hp ht x
  rw [← norm_pow,← norm_pow,← norm_mul] at he
  rcases max_choice ‖x.re^2‖ ‖t*x.im^2‖ with h|h
  · rw [h] at he
    have hn := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hx : ‖x.re^2‖ ≠ 0)
    exact .inl ((same_val hx hn he).trans (by simp [Padic.valuation_pow]))
  rw [h] at he
  have hn := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hx : ‖t*x.im^2‖ ≠ 0)
  right
  rw [same_val hx hn he,Padic.valuation_mul (center ht) (right_ne_zero_of_mul hn),
    Padic.valuation_pow]
  norm_num

theorem choose_sign (hp : p ≠ 2) (ht : ¬ IsSquare t) (hw : w^2 = x.norm) :
    ∃ z : ℚ_[p], z^2 = x.norm ∧ ‖(x.re+z)/2‖ = ‖w‖ := by
  have h : ‖x.re‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← norm_pow w,hw,norm_exact hp ht]
    exact le_max_left _ _
  have h₁ := (Padic.nonarchimedean x.re w).trans (max_le h le_rfl)
  have h₂ := (Elliptic.Odd.norm_sub_le x.re w).trans (max_le h le_rfl)
  rcases h₁.lt_or_eq with hl|he
  · refine ⟨-w,by rw [neg_sq,hw],?_⟩
    rw [norm_div,Family.PadicH.two_norm hp,div_one,← sub_eq_add_neg]
    refine h₂.antisymm (le_of_not_gt fun h' => ?_)
    have hg := (Elliptic.Odd.norm_sub_le _ _).trans_lt (max_lt hl h')
    rw [show x.re+w-(x.re-w) = 2*w by ring,norm_mul,Family.PadicH.two_norm hp,one_mul] at hg
    exact lt_irrefl _ hg
  exact ⟨w,hw,by rw [norm_div,he,Family.PadicH.two_norm hp,div_one]⟩

theorem trace_factor (hw : w^2 = x.norm) (ha : a = (x.re+w)/2) (hn : a ≠ 0) :
    x = algebraMap ℚ_[p] (Ext t) a * (⟨1,x.im/(2*a)⟩ : Ext t)^2 := by
  rw [norm_formula] at hw
  rw [pow_two]
  apply QuadraticAlgebra.ext
  · change x.re = a*(1*1+t*(x.im/(2*a))*(x.im/(2*a)))+t*0*_
    rw [mul_zero,zero_mul,add_zero]
    field_simp
    linear_combination -hw + (4*x.re-4*a-2*(x.re+w))*ha
  change x.im = a*(1*(x.im/(2*a))+x.im/(2*a)*1+0*(x.im/(2*a))*(x.im/(2*a))) + 0*_+0*0*_
  simp only [zero_mul,add_zero,one_mul,mul_one]
  field_simp
  ring

theorem unramified (hp : p ≠ 2) (ht : ¬ IsSquare t) (h0 : (cl t).1 = 0)
    (hx : x.norm ≠ 0) :
    IsSquare x ↔ cl x.norm = 0 ∧ 4 ∣ x.norm.valuation := by
  have hev := (parity t).mp h0
  constructor
  · intro hs
    refine ⟨norm_square hx hs,?_⟩
    obtain ⟨y,hy⟩ := hs
    rw [hy,map_mul] at hx ⊢
    have hn := left_ne_zero_of_mul hx
    have he := norm_depth hp ht hn
    rw [Padic.valuation_mul hn hn]
    omega
  rintro ⟨h,hv⟩
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp ((square_iff hp hx).mpr h)
  have hn : u ≠ 0 := fun he => by simp [he,hx] at hu
  obtain ⟨z,hz,he⟩ := choose_sign hp ht hu.symm
  let a := (x.re+z)/2
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hn)
  have hf : (cl a).1 = 0 := by
    rw [hu,Padic.valuation_pow] at hv
    rw [parity a,same_val ha hn he]
    omega
  have hg : cl a = 0 ∨ cl a = cl t := by
    have hk := mt (square_iff hp (center ht)).mpr ht
    by_cases h1 : (cl a).2 = 0
    · exact .inl (Prod.ext hf h1)
    have h2 : (cl t).2 ≠ 0 := fun h2 => hk (Prod.ext h0 h2)
    exact .inr (Prod.ext (hf.trans h0.symm) ((odd_bit h1).trans (odd_bit h2).symm))
  exact (trace_factor hz (show a = _ from rfl) ha).symm ▸
    ((scalar_square hp ht ha).mpr hg).mul (IsSquare.sq _)


theorem ramified_lead (ht : ¬ IsSquare t) (h0 : (cl t).1 ≠ 0)
    (hx : x.norm ≠ 0) (hs : cl x.norm = 0) :
    ‖t‖*‖x.im‖^2 < ‖x.re‖^2 := by
  by_contra! h
  have hn : t*x.im^2 ≠ 0 := by
    intro he
    rw [← norm_pow x.im,← norm_mul,he,norm_zero] at h
    have he' := le_antisymm h (sq_nonneg _)
    rw [norm_formula,he,sub_zero] at hx
    exact hx (by rw [← norm_eq_zero, norm_pow,he'])
  have hc : ¬ 2 ∣ (t*x.im^2).valuation := by
    rw [Padic.valuation_mul (center ht) (right_ne_zero_of_mul hn),Padic.valuation_pow]
    have ht' := mt (parity t).mpr h0
    omega
  have he : ‖x.re‖^2 < ‖t‖*‖x.im‖^2 := by
    apply lt_of_le_of_ne h
    intro he
    rw [← norm_pow,← norm_pow,← norm_mul] at he
    have hr := norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hn : ‖x.re^2‖ ≠ 0)
    apply hc
    rw [same_val hn hr he.symm,Padic.valuation_pow]
    omega
  have hg : ‖x.norm‖ = ‖t*x.im^2‖ := by
    rw [norm_formula,norm_sub_rev]
    exact norm_dom (by rwa [norm_mul,norm_pow,norm_pow])
  apply hc
  rw [same_val hn hx hg.symm,← parity,hs]
  rfl

theorem ramified (hp : p ≠ 2) (ht : ¬ IsSquare t) (h0 : (cl t).1 ≠ 0)
    (hx : x.norm ≠ 0) :
    IsSquare x ↔ cl x.norm = 0 ∧ (cl x.re = 0 ∨ cl x.re = cl t) := by
  by_cases hs : cl x.norm = 0
  case neg => exact iff_of_false (mt (norm_square hx) hs) (fun h => hs h.1)
  have h := ramified_lead ht h0 hx hs
  have hr : x.re ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (mul_nonneg (norm_nonneg _) (sq_nonneg _)).not_gt h
  let y := algebraMap ℚ_[p] (Ext t) x.re
  have he : ‖(y-x).norm‖ < ‖x.norm‖ ∧ ‖(x-y).norm‖ < ‖y.norm‖ := by
    rw [norm_exact hp ht (y-x),norm_exact hp ht x,norm_exact hp ht (x-y),norm_exact hp ht y]
    change max (‖x.re-x.re‖^2) (‖t‖*‖0-x.im‖^2) < _ ∧
      max (‖x.re-x.re‖^2) (‖t‖*‖x.im-0‖^2) < max (‖x.re‖^2) (‖t‖*‖(0:ℚ_[p])‖^2)
    simp [max_eq_left h.le, max_eq_right (mul_nonneg (norm_nonneg t) (sq_nonneg ‖x.im‖)),
      h]
  constructor
  · intro hsq
    obtain ⟨u,hu⟩ := (same_class hp ht he.1).1
    refine ⟨hs,(scalar_square hp ht hr).mp ?_⟩
    change IsSquare y
    rw [hu]
    exact hsq.mul (IsSquare.sq _)
  intro hsq
  obtain ⟨u,hu⟩ := (same_class hp ht he.2).1
  rw [hu]
  exact ((scalar_square hp ht hr).mpr hsq.2).mul (IsSquare.sq _)

end TwistCompatibility.Genus2.MumfordV6.Quadratic
