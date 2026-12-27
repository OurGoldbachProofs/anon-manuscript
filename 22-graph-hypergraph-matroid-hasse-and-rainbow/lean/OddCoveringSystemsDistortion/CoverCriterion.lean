import Mathlib
import OddCoveringSystemsDistortion.CoverProcess

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def reached (L : List Class) (N x : ℕ) : ℚ :=
  bitR (decide (∃ c ∈ L, c.2 ∣ N ∧ x % c.2 = c.1 % c.2))

variable {L : List Class} {s : Stage} {t : List Stage}

theorem reached_lift (L : List Class) (N x y : ℕ) :
    reached L N (x + N * y) = reached L N x := by
  have e (m : ℕ) (hm : m ∣ N) : (x + N * y) % m = x % m := old_mod hm _ _
  unfold reached
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨c,hc,hm,h⟩ <;> exact ⟨c,hc,hm,by simpa only [e _ hm] using h⟩

theorem reached_step (L : List Class) (s : Stage) (t : List Stage) (x : ℕ) :
    reached L (sizeQ (s :: t)) x ≤ reached L (sizeQ t) x + bitR (newBad L s t x) := by
  unfold reached newBad arrived bitR
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨c,hc,hm,hx⟩ := h
    by_cases he : c.2 ∣ sizeQ t
    · rw [ite_eq_left (show ∃ b ∈ L, b.2 ∣ sizeQ t ∧ x % b.2 = b.1 % b.2 from ⟨c,hc,he,hx⟩)]
      split <;> norm_num
    · rw [ite_eq_left (show ∃ b ∈ L, b.2 ∣ sizeQ (s :: t) ∧ ¬b.2 ∣ sizeQ t ∧
        x % b.2 = b.1 % b.2 from ⟨c,hc,hm,he,hx⟩)]
      split <;> norm_num
  · split_ifs <;> norm_num

theorem union_le_loss (hp : Proper L) (hv : Valid t) :
    expect L t (reached L (sizeQ t)) ≤ lossSum L t := by
  induction t with
  | nil =>
    have hn : ¬ ∃ c ∈ L, c.2 ∣ 1 ∧ 0 % c.2 = c.1 % c.2 := by
      rintro ⟨c,hc,hm,_⟩
      exact (not_le.mpr (hp c hc)) (Nat.le_of_dvd Nat.one_pos hm)
    simp only [expect_nil, reached, sizeQ, bitR, lossSum, decide_eq_true_eq ]
    rw [ite_eq_right hn]
  | cons s t ih =>
    apply (expect_mono L hv (reached_step L s t)).trans
    rw [expect_add, old_marginal L hv (reached_lift L _), lossSum]
    exact add_le_add_left (ih (valid_tail hv)) _

theorem loss_of_cover (hp : Proper L) (hv : Valid t) (hq : ∀ c ∈ L, c.2 ∣ sizeQ t)
    (h : Covers L) : 1 ≤ lossSum L t := by
  have he : reached L (sizeQ t) = fun _ => 1 := by
    funext n
    obtain ⟨c,hc,hit⟩ := h n
    have hh : ∃ b ∈ L, b.2 ∣ sizeQ t ∧ n % b.2 = b.1 % b.2 := ⟨c,hc,hq c hc,hit⟩
    simp [reached, bitR, hh]
  have hu := union_le_loss hp hv
  rw [he, expect_total L hv] at hu
  exact hu

theorem nonempty_by_distortion (hp : Proper L) (hv : Valid t) (hq : ∀ c ∈ L, c.2 ∣ sizeQ t)
    (h : lossSum L t < 1) : (uncovered L (sizeQ t)).Nonempty :=
  (uncovered_nonempty_iff (sizeQ_pos hv) hq).mpr fun hc =>
    (not_le.mpr h) (loss_of_cover hp hv hq hc)

def budget (b : Stage → List Stage → ℚ) : List Stage → ℚ
  | [] => 0
  | s :: t => budget b t + b s t

theorem loss_le_budget (b : Stage → List Stage → ℚ) (hv : Valid t)
    (h : ∀ u v, u :: v <:+ t → stageMass L u v ≤ b u v) :
    lossSum L t ≤ budget b t := by
  induction t with
  | nil => exact le_rfl
  | cons s t ih =>
    rw [lossSum, budget]
    exact add_le_add (ih (valid_tail hv) (fun u v huv => h u v (huv.trans
      (List.suffix_cons _ _)))) (h s t (List.suffix_refl _))

theorem rational_certificate (b : Stage → List Stage → ℚ) (hp : Proper L)
    (hv : Valid t) (hq : ∀ c ∈ L, c.2 ∣ sizeQ t)
    (h : ∀ u v, u :: v <:+ t → stageMass L u v ≤ b u v) (small : budget b t < 1) :
    (uncovered L (sizeQ t)).Nonempty :=
  nonempty_by_distortion hp hv hq ((loss_le_budget b hv h).trans_lt small)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.reached_lift
#print axioms OddCoveringSystemsDistortion.reached_step
#print axioms OddCoveringSystemsDistortion.union_le_loss
#print axioms OddCoveringSystemsDistortion.loss_of_cover
#print axioms OddCoveringSystemsDistortion.nonempty_by_distortion
#print axioms OddCoveringSystemsDistortion.loss_le_budget
#print axioms OddCoveringSystemsDistortion.rational_certificate
