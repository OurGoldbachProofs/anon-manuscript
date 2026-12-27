module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmFailure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def base (u v : ℕ) : ℝ := ((u:ℝ)/v)^2

theorem real_certificate {u v k : ℕ} (hv : 0 < v) (hu : v < u) (h : u.Coprime v)
    (bad : ¬ Good u v k) :
    let d := divisor u v k
    0 < (d:ℝ) ∧ ∃ a b c : ℕ, Triple a b c ∧ (v:ℝ)^k < c ∧ (u:ℝ)^k < c*(d:ℝ) ∧
      (rad (a*b*c):ℝ) * (d:ℝ)^2 < rad (u*v) * base u v ^ k := by
  obtain ⟨hd,a,b,c,ht,hv',hu',hr⟩ := failure_certificate hv hu h bad
  refine ⟨by exact_mod_cast hd, a,b,c,ht,by exact_mod_cast hv',by exact_mod_cast hu',?_⟩
  unfold base
  rw [pow_right_comm, div_pow, div_pow, ← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity)).mpr
  exact_mod_cast hr

theorem base_pos {u v : ℕ} (hv : 0 < v) (hu : v < u) : 0 < base u v := by
  have := hv.trans hu
  unfold base
  positivity

theorem base_gt_one {u v : ℕ} (hv : 0 < v) (hu : v < u) : 1 < base u v :=
  one_lt_pow₀ ((one_lt_div (by positivity)).mpr (by exact_mod_cast hu)) (by decide)

end Iwm
