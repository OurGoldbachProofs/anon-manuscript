import TwistCompatibility.Elliptic.Instances.TrialCheck
import TwistCompatibility.Elliptic.Instances.NewPlace

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module
set_option maxHeartbeats 1200000

theorem trial_primes : ∀ t ∈ trialsFour, t.d.natAbs.Prime ∧ ∀ c ∈ examples, unitInput c t.d := by
  unfold unitInput
  decide +kernel

theorem trial_labels : ∀ t ∈ trialsFour, t.l = actualLabel t.d := by
  decide +kernel

theorem trial_words : ∀ t ∈ trialsFour, t.z = examples.map (fun c => word t.d c.ps) := by
  norm_num [trialsFour,examples,first,second,third,fourth,word,symbolDigit]

theorem trial_exact {t : Trial} (h : t ∈ trialsFour) :
    examples.map (fun c => finrank F (newKernel c t.d)) = t.values := by
  have hv : trialScores t = t.values := eq_of_beq (List.all_eq_true.mp trial_check t h)
  have hs : trialScores t = examples.map (fun c => score c (actualLabel t.d) (word t.d c.ps)) := by
    rw [trialScores,trial_labels t h,trial_words t h]
    rfl
  rw [← hv,hs]
  apply List.map_congr_left
  intro c hc
  rw [newKernel_eq (List.mem_append.mpr (Or.inl hc)) ((trial_primes t h).2 c hc),
    score_eq (List.all_eq_true.mp localDimensions c hc) (label_mem t.d) (word_mem c t.d)]

/-- Each triple is witnessed by a signed new prime, with the two unit
equations at that prime included in every kernel. -/
theorem triples_realized (i : ℕ) (hi : i < 4) :
    ∃ d : ℤ, d.natAbs.Prime ∧ (∀ c ∈ examples, unitInput c d) ∧
      ∀ c ∈ examples.eraseIdx i, finrank F (newKernel c d) ≤ 1 := by
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp trial_small _ (List.mem_range.mpr hi))
  refine ⟨_,(trial_primes t ht).1,(trial_primes t ht).2,?_⟩
  intro c hc
  have hv := List.mem_map_of_mem (f := fun c => finrank F (newKernel c t.d)) hc
  rw [← List.eraseIdx_map,trial_exact ht] at hv
  exact of_decide_eq_true (List.all_eq_true.mp h _ hv)

end TwistCompatibility.Elliptic.Descent
