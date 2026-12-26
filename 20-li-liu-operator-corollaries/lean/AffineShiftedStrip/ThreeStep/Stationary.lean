import Mathlib
import AffineShiftedStrip.ThreeStep.LocalDepth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.ThreeStep
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K]

def eliminant (H a c r t : K) : K[X] :=
  C (-a^2)*X^5 + C t*X^4 + C (2*a^2*c^2)*X^3 +
  C (-H*r-2*t*c^2)*X^2 + C (r^2+H^2*c^2-a^2*c^4)*X^1 + C (t*c^4-H*r*c^2)

def vertical (H a y t : K) : K[X] :=
  C y*X^2 + C (-H)*X^1 + C (t-y*a^2)

theorem eliminant_ne (H a c r t : K) (hH : H ≠ 0) (hc : a ≠ 0 ∨ c ≠ 0) :
    eliminant H a c r t ≠ 0 := by
  intro h
  have coeffs (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) h
  have h5 := coeffs 5
  have h4 := coeffs 4
  have h2 := coeffs 2
  have h1 := coeffs 1
  simp only [eliminant,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at h5 h4 h2 h1
  norm_num at h5 h4 h2 h1
  subst a t
  simp [hH] at hc h2
  simp [hH,hc,h2] at h1

theorem vertical_bound (H a y t : K) (hH : H ≠ 0) (s : Finset (K × K))
    (hs : ∀ v ∈ s, v.2 = y ∧ y*(v.1^2-a^2) = H*v.1-t) :
    s.card ≤ 2 := by
  classical
  have hn : vertical H a y t ≠ 0 := by
    intro eq
    have h := congrArg (fun p : K[X] => p.coeff 1) eq
    simp only [vertical,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at h
    norm_num [hH] at h
  have hd : (vertical H a y t).natDegree ≤ 2 := by unfold vertical; compute_degree!
  refine le_trans (card_le_card_of_injOn Prod.fst (t := (vertical H a y t).roots.toFinset)
    ?_ ?_) ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))
  · intro v hv
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots hn,IsRoot.def]
    simp only [vertical,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination (hs v hv).2
  · intro v hv w hw e
    exact Prod.ext e ((hs v hv).1.trans (hs w hw).1.symm)

/-- Counts both the regular and singular fibres, uniformly in the two twists. -/
theorem depth_two (H a c r t : K) (hH : H ≠ 0) (hc : a ≠ 0 ∨ c ≠ 0)
    (s : Finset (K × K)) (hs : ∀ v ∈ s,
      v.1*(v.2^2-c^2) = H*v.2-r ∧ v.2*(v.1^2-a^2) = H*v.1-t) :
    s.card ≤ 10 := by
  classical
  have hd : (eliminant H a c r t).natDegree ≤ 5 := by unfold eliminant; compute_degree!
  have f : ∀ v ∈ s, v.2 ∈ (eliminant H a c r t).roots.toFinset := by
    intro v hv
    rw [Multiset.mem_toFinset,mem_roots (eliminant_ne H a c r t hH hc),IsRoot.def]
    simp only [eliminant,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination eliminate_midpoint H v.1 v.2 a c r t (hs v hv).1 (hs v hv).2
  have fiber (y : K) : (s.filter (fun v => v.2 = y)).card ≤ 2 := by
    apply vertical_bound H a y t hH
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    exact ⟨e,e ▸ (hs v h).2⟩
  refine (card_le_mul_card_image_of_maps_to (f := Prod.snd) f 2 (fun y _ => fiber y)).trans ?_
  exact Nat.mul_le_mul_left 2 ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))

theorem exceptional_depth [Fintype K] (H a t : K) (hH : H ≠ 0)
    (s : Finset (K × K)) (hs : ∀ v ∈ s, v.2*(v.1^2-a^2) = H*v.1-t) :
    s.card ≤ 2 * Fintype.card K := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := univ)
    (fun v _ => mem_univ _) 2 ?_
  intro y _
  apply vertical_bound H a y t hH
  intro v hv
  obtain ⟨h,e⟩ := mem_filter.mp hv
  exact ⟨e,e ▸ hs v h⟩

end
end AffineShiftedStrip.ThreeStep
