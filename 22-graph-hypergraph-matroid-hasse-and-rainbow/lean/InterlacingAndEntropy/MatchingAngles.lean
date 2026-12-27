module
public import InterlacingAndEntropy.MatchingRoots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real


def angles (M : Multiset ℂ) (x t : ℝ) : ℝ :=
  (M.map fun r => arg ((t : ℂ) * (x - r) + (1 - t) * I)).sum

def above (M : Multiset ℂ) (x : ℝ) : ℕ := (M.filter fun r => x < r.re).card

theorem angles_zero (M : Multiset ℂ) (x : ℝ) :
    angles M x 0 = (M.card : ℝ) * (π / 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [angles]
  | cons a M ih =>
    simp only [angles, Multiset.map_cons, Multiset.sum_cons, ofReal_zero, zero_mul, sub_zero,
      one_mul, zero_add, arg_I,Multiset.card_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih]
    ring

theorem angles_one (M : Multiset ℂ) (hM : ∀ r ∈ M, r.im = 0) (x : ℝ) :
    angles M x 1 = (above M x : ℝ) * π := by
  induction M using Multiset.induction_on with
  | empty => simp [angles,above]
  | cons a M ih =>
    have hr := ih fun r hr => hM r (Multiset.mem_cons_of_mem hr)
    have ha : (a.re : ℂ) = a := Complex.ext rfl (by simp [hM a (by simp)])
    simp only [angles,above, Multiset.map_cons, Multiset.sum_cons, ofReal_one,one_mul, sub_self,
      zero_mul, add_zero] at hr ⊢
    rw [hr,show (x:ℂ) - a = ↑(x - a.re) by rw [ofReal_sub,ha]]
    by_cases hx : x < a.re
    · rw [Multiset.filter_cons_of_pos (p := fun r : ℂ => x < r.re) M hx, arg_ofReal_of_neg (sub_neg.mpr hx)]
      simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      ring
    · rw [Multiset.filter_cons_of_neg (p := fun r : ℂ => x < r.re) M hx, arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx)),
        zero_add]

theorem angles_continuous (M : Multiset ℂ) (hM : ∀ r ∈ M, r.im = 0) {x : ℝ}
    (hx : ∀ r ∈ M, x ≠ r.re) : ContinuousOn (angles M x) (Set.Icc 0 1) := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [funext (show ∀ t, angles 0 x t = 0 by simp [angles])]
    exact continuousOn_const
  | cons a M ih =>
    have ht := ih (fun r hr => hM r (Multiset.mem_cons_of_mem hr))
      (fun r hr => hx r (Multiset.mem_cons_of_mem hr))
    let w := fun t : ℝ => (t : ℂ) * (x - a) + (1 - t) * I
    have ha := hM a (by simp)
    have hi (t : ℝ) : (w t).im = 1 - t := by simp [w,ha]
    have hc : Continuous w := by unfold w; fun_prop
    have hn : ∀ t ∈ Set.Icc (0:ℝ) 1, w t ≠ 0 := by
      intro t _ h
      have hh := hi t
      rw [h,zero_im] at hh
      have he : t = 1 := by linarith
      subst t
      apply hx a (by simp)
      have := congrArg Complex.re h
      simpa [w,sub_eq_zero] using this
    have harg : ContinuousOn (fun t => arg (w t)) (Set.Icc 0 1) := by
      have hq := (continuous_re.comp hc).continuousOn.div hc.norm.continuousOn
        (fun t ht => norm_ne_zero_iff.mpr (hn t ht))
      refine hq.arccos.congr ?_
      intro t ht
      exact arg_of_im_nonneg_of_ne_zero ((hi t).symm ▸ sub_nonneg.mpr ht.2) (hn t ht)
    refine (harg.add ht).congr ?_
    intro t _
    simp [angles,w]

def point (x t : ℝ) : ℂ := x + ↑((1-t)/t) * I

theorem angles_prod (M : Multiset ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let z := (M.map fun a => point x t - a).prod
    (‖z‖ : ℂ) * exp (↑(angles M x t) * I) = z := by
  induction M using Multiset.induction_on with
  | empty => simp [angles]
  | cons a M ih =>
    have hp : (t : ℂ) * (x - a) + (1 - t) * I = t * (point x t - a) := by
      have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [point, ofReal_div,ofReal_sub,ofReal_one]
      field_simp
      ring
    have he : angles (a ::ₘ M) x t = arg (point x t - a) + angles M x t := by
      rw [angles,Multiset.map_cons,Multiset.sum_cons,hp,arg_real_mul _ ht]
      rfl
    dsimp only at ih ⊢
    rw [he,Multiset.map_cons,Multiset.prod_cons,norm_mul,ofReal_mul,ofReal_add,add_mul,exp_add,
      mul_mul_mul_comm,norm_mul_exp_arg_mul_I,ih]

theorem angles_eval {p : ℂ[X]} (hm : p.Monic) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ↑‖p.eval (point x t)‖ * exp (↑(angles p.roots x t) * I) = p.eval (point x t) := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm]
  exact angles_prod _ _ ht

variable {p q : ℂ[X]}

theorem no_crossing (hp : p.Monic) (hq : q.Monic)
    (hr : ∀ z : ℂ, 0 < z.im → 0 < (p.eval z / q.eval z).im) (x : ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    angles p.roots x t - angles q.roots x t ≠ 0 ∧
    angles p.roots x t - angles q.roots x t ≠ π := by
  have hw : 0 < (point x t).im := by
    simpa [point] using div_pos (sub_pos.mpr ht') ht
  have hh := hr (point x t) hw
  have he : p.eval (point x t) / q.eval (point x t) =
      (↑(‖p.eval (point x t)‖ / ‖q.eval (point x t)‖) : ℂ) *
      exp (↑(angles p.roots x t - angles q.roots x t) * I) := by
    rw [ofReal_div, ofReal_sub,sub_mul, exp_sub, div_mul_div_comm,
      angles_eval hp x ht, angles_eval hq x ht]
  rw [he] at hh
  constructor <;> intro h <;> rw [h] at hh
  · simp at hh
  · simp [exp_pi_mul_I] at hh

theorem next_gap (M : Multiset ℂ) (x : ℝ) :
    ∃ y : ℝ, x < y ∧ ∀ r ∈ M, r.re ≤ x ∨ y < r.re := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨x+1,by linarith,by simp⟩
  | cons a M ih =>
    obtain ⟨y,hxy,hy⟩ := ih
    by_cases ha : a.re ≤ x
    · refine ⟨y,hxy,?_⟩
      simpa using And.intro (Or.inl (b := y < a.re) ha) hy
    · have ht : x < (a.re + x) / 2 := by linarith
      refine ⟨min y ((a.re + x)/2), lt_min hxy ht, ?_⟩
      intro r hr
      rcases Multiset.mem_cons.mp hr with rfl|hm
      · exact Or.inr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      exact (hy r hm).imp_right (lt_of_le_of_lt (min_le_left _ _))

theorem gap_eq {M : Multiset ℂ} {x y : ℝ} (h : x < y)
    (hg : ∀ r ∈ M, r.re ≤ x ∨ y < r.re) :
    above M x = above M y ∧ ∀ r ∈ M, y ≠ r.re := by
  constructor
  · unfold above
    congr 1
    apply Multiset.filter_congr
    intro r hr
    have := hg r hr
    constructor <;> intro <;> rcases this with h'|h' <;> linarith
  · intro r hr
    rcases hg r hr with h'|h' <;> linarith

/-- In every strict upper tail, counting multiplicity, the two root counts
differ by zero or one, with the possible extra root in the numerator. -/
theorem interlace_of_upper (hp : p.Monic) (hq : q.Monic)
    (hp' : ∀ r ∈ p.roots, r.im = 0) (hq' : ∀ r ∈ q.roots, r.im = 0)
    (hd : p.roots.card = q.roots.card + 1)
    (hr : ∀ z : ℂ, 0 < z.im → 0 < (p.eval z / q.eval z).im) (x : ℝ) :
    above q.roots x ≤ above p.roots x ∧ above p.roots x ≤ above q.roots x + 1 := by
  obtain ⟨y,hxy,hy⟩ := next_gap (p.roots + q.roots) x
  obtain ⟨hp₁,hp₂⟩ := gap_eq (M := p.roots) hxy (fun r h => hy r (Multiset.mem_add.mpr (.inl h)))
  obtain ⟨hq₁,hq₂⟩ := gap_eq (M := q.roots) hxy (fun r h => hy r (Multiset.mem_add.mpr (.inr h)))
  rw [hp₁,hq₁]
  let f := fun t => angles p.roots y t - angles q.roots y t
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    (angles_continuous _ hp' hp₂).sub (angles_continuous _ hq' hq₂)
  have hz : f 0 = π / 2 := by
    dsimp [f]
    rw [angles_zero,angles_zero,hd,Nat.cast_add,Nat.cast_one]
    ring
  have ho : f 1 = (above p.roots y : ℝ) * π - (above q.roots y : ℝ) * π := by
    dsimp [f]
    rw [angles_one _ hp',angles_one _ hq']
  have hπ := Real.pi_pos
  constructor
  · by_contra! hh
    have hn : f 1 < 0 := by
      rw [ho]
      exact sub_neg.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hh) hπ)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc (show 0 ∈ Set.Icc (f 1) (f 0)
      from ⟨hn.le,by linarith⟩)
    have h₀ : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h] at he; linarith)
    have h₁ : t < 1 := ht.2.lt_of_ne (by intro h; rw [h] at he; linarith)
    exact (no_crossing hp hq hr y h₀ h₁).1 he
  · by_contra! hh
    have hn : π < f 1 := by
      have ht : (above q.roots y : ℝ)+1 < (above p.roots y : ℝ) := by exact_mod_cast hh
      nlinarith [mul_lt_mul_of_pos_right ht hπ]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc (show π ∈ Set.Icc (f 0) (f 1)
      from ⟨by linarith,hn.le⟩)
    have h₀ : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h] at he; linarith)
    have h₁ : t < 1 := ht.2.lt_of_ne (by intro h; rw [h] at he; linarith)
    exact (no_crossing hp hq hr y h₀ h₁).2 he
end InterlacingAndEntropy.Matching
