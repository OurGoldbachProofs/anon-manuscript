import AffineShiftedStrip.CartierDeletion.HallBarrier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.CartierDeletion.HallBarrier
open Complex
noncomputable section

theorem direction (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖:ℂ)*u := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  refine ⟨z/(‖z‖:ℂ), ?_, ?_⟩
  · simp [h]
  · exact (mul_div_cancel₀ z (by exact_mod_cast hp.ne' : (‖z‖:ℂ) ≠ 0)).symm

theorem disk_two (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a+b = z := by
  obtain ⟨u,hu,eq⟩ := direction z
  let r := ‖z‖/2
  let t := Real.sqrt (1-r^2)
  have ht : t^2 = 1-r^2 := Real.sq_sqrt (by unfold r; nlinarith [norm_nonneg z])
  let a : ℂ := ⟨r,t⟩
  have ha : ‖a‖ = 1 := by
    have ha2 : ‖a‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change r*r+t*t=1
      nlinarith
    nlinarith [norm_nonneg a]
  refine ⟨a*u,(star a)*u,by simp [ha,hu],by simp [ha,hu],?_⟩
  rw [← add_mul, show a + star a = (‖z‖:ℂ) by
    apply Complex.ext <;> simp [a,r]]
  exact eq.symm

/-- Every disk of integral radius at least two is filled exactly, with
one unit phase per available prime. -/
theorem disk (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (n:ℝ)+2) :
    ∃ v : List ℂ, v.length = n+2 ∧ (∀ a ∈ v, ‖a‖ = 1) ∧ v.sum = z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨a,b,ha,hb,e⟩ := disk_two z (by simpa using hz)
    exact ⟨[a,b],by simp, by simp [ha,hb], by simpa using e⟩
  | succ n ih =>
    obtain ⟨u,hu,eq⟩ := direction z
    have small : ‖z-u‖ ≤ (n:ℝ)+2 := by
      rw [show z-u=((‖z‖:ℂ)-1)*u by rw [sub_mul,one_mul,← eq],
        norm_mul,hu,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs]
      push_cast at hz
      exact abs_le.mpr ⟨by linarith [norm_nonneg z],by linarith⟩
    obtain ⟨v,hv,hs,he⟩ := ih _ small
    exact ⟨u::v,by simp [hv,Nat.add_assoc],List.forall_mem_cons.mpr ⟨hu,hs⟩,by simp [he]⟩

/-- The old prime powers have already contributed prior. This exact
step makes the new logarithmic derivative coefficient equal to target. -/
theorem new_layer (j n : ℕ) (target prior : ℂ) (hj : 0 < j)
    (supply : ‖target-prior‖ ≤ (j:ℝ)*(n+2:ℝ)) :
    ∃ v : List ℂ, v.length = n+2 ∧ (∀ a ∈ v, ‖a‖ = 1) ∧ (j:ℂ)*v.sum + prior = target := by
  have h : ‖(target-prior)/(j:ℂ)‖ ≤ (n:ℝ)+2 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    rwa [mul_comm]
  obtain ⟨v,hv,hu,he⟩ := disk n _ h
  refine ⟨v,hv,hu,?_⟩
  rw [he,mul_div_cancel₀ _ (show (j:ℂ) ≠ 0 by exact_mod_cast hj.ne')]
  ring

end
end AffineShiftedStrip.CartierDeletion.HallBarrier
