import Mathlib
import OddCoveringSystemsDistortion.CoverClassicComparison
import OddCoveringSystemsDistortion.CoverClassicExact
import OddCoveringSystemsDistortion.CoverMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

theorem sqStage_bound (L : List Class) (hd : Distinct L) {p : ℕ} {ps : List ℕ}
    (hp : 3 ≤ p) (hps : ∀ q ∈ ps, 3 ≤ q)
    (hv : Valid (sqStage p :: ps.map sqStage)) :
    stageMass L (sqStage p) (ps.map sqStage) ≤ sqLaw ps (sqBill p) := by
  apply sqStage_transfer L hp hps hv (fun d => residueOf L (d*p))
  intro x
  apply (alpha_le hd hv x).trans
  simp only [envelope, sqStage, Finset.sum_range_one, zero_add, pow_one, sqScore, tally]
  exact le_of_eq (by ring)

theorem sqLoss_chain (L : List Class) (hd : Distinct L) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 3 ≤ p) (hv : Valid (ps.map sqStage)) (f : ℕ → ℚ) :
    lossSum L (ps.map sqStage) + sqLaw ps f ≤ sqPrice f ps.reverse 0 := by
  induction ps generalizing f with
  | nil => simp [lossSum, sqLaw, sqPrice]
  | cons p ps ih =>
    rw [List.map_cons] at hv ⊢
    have hp' (q : ℕ) (hq : q ∈ ps) := hp q (List.mem_cons_of_mem _ hq)
    have hst := sqStage_bound L hd (hp p (by simp)) hp' hv
    rw [lossSum, List.reverse_cons, sqPrice_snoc]
    apply le_trans _ (ih hp' (valid_tail hv) (sqStep p f))
    rw [sqLaw_step, ← add_assoc]
    exact add_le_add_left (add_le_add_right hst _) _

/-- The sum of the actual distorted masses is below one, with no prime cutoff. -/
theorem sqLossTotal (L : List Class) (hd : Distinct L) (ps : List ℕ)
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p)
    (hv : Valid ((ps.map (fun p => (p, 1, sqDelta p))).reverse)) :
    lossSum L ((ps.map (fun p => (p, 1, sqDelta p))).reverse) < 1 := by
  change Valid ((ps.map sqStage).reverse) at hv
  change lossSum L (ps.map sqStage).reverse < 1
  rw [← List.map_reverse] at hv ⊢
  have he := sqLoss_chain L hd ps.reverse
    (fun p h => (hp p (List.mem_reverse.mp h)).2) hv (fun _ => 0)
  rw [sqLaw_zero, add_zero, List.reverse_reverse] at he
  exact lt_of_le_of_lt he (sqPrice_lt_one ps hs hp)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.sqStage_bound
#print axioms OddCoveringSystemsDistortion.sqLoss_chain
#print axioms OddCoveringSystemsDistortion.sqLossTotal
