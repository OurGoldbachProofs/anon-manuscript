import CaccettaHaggkvistFlagAlgebraSystems.ChcIndAcyclic
import CaccettaHaggkvistFlagAlgebraSystems.ChcIndCSS

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (A : V → V → Prop)

/-- A set of arcs whose removal leaves no positive closed walk. -/
def Feedback (E : Finset (V × V)) : Prop :=
  (∀ p ∈ E, A p.1 p.2) ∧ ∀ k, ¬ Short (fun x y => A x y ∧ (x,y) ∉ E) k

variable [Fintype V]

noncomputable def violations (f : V → ℕ) : Finset (V × V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter (fun p => CSS.bad A f p.1 p.2)

@[simp] theorem mem_violations {A : V → V → Prop} {f : V → ℕ} {x y : V} :
    (x,y) ∈ violations A f ↔ A x y ∧ f y ≤ f x := by
  classical
  unfold violations
  rw [Finset.mem_filter, Finset.mem_product]
  simp [CSS.bad]

theorem violations_card (f : V → ℕ) :
    (violations A f).card = CSS.loss A Finset.univ f := by
  classical
  simp only [violations, CSS.loss, CSS.mass, localOut, Finset.card_filter, Finset.sum_product]

theorem violations_feedback (f : V → ℕ) : Feedback A (violations A f) := by
  refine ⟨?_, CSS.no_return_of_ranking f ?_⟩
  · rintro ⟨x,y⟩ h
    exact (mem_violations.mp h).1
  · rintro x y ⟨e,hn⟩
    exact lt_of_not_ge fun h => hn (mem_violations.mpr ⟨e,h⟩)

theorem feedback_ranking {A : V → V → Prop} {E : Finset (V × V)} (h : Feedback A E) :
    ∃ f, violations A f ⊆ E := by
  classical
  obtain ⟨f,hf⟩ := CSS.ranking_of_no_return Finset.univ h.2
  refine ⟨f, ?_⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨e,hxy⟩ := mem_violations.mp hp
  by_contra hn
  exact (not_lt_of_ge hxy) (hf x (Finset.mem_univ _) y (Finset.mem_univ _) ⟨e,hn⟩)

theorem feedback_exists : ∃ n : ℕ, ∃ E, Feedback A E ∧ E.card = n :=
  ⟨_,_,violations_feedback A (fun _ => 0),rfl⟩

/-- Minimum number of deleted arcs. -/
noncomputable def beta : ℕ := by
  classical
  exact Nat.find (feedback_exists A)

theorem beta_attained : ∃ E, Feedback A E ∧ E.card = beta A := by
  classical
  exact Nat.find_spec (feedback_exists A)

theorem beta_le_card {A : V → V → Prop} {E : Finset (V × V)} (h : Feedback A E) :
    beta A ≤ E.card := by
  classical
  exact Nat.find_min' (feedback_exists A) ⟨E,h,rfl⟩

theorem beta_le_loss (f : V → ℕ) : beta A ≤ CSS.loss A Finset.univ f :=
  (beta_le_card (violations_feedback A f)).trans_eq (violations_card A f)

theorem beta_optimal_ranking : ∃ f, CSS.loss A Finset.univ f = beta A := by
  obtain ⟨E,he,hc⟩ := beta_attained A
  obtain ⟨f,hf⟩ := feedback_ranking he
  refine ⟨f,le_antisymm ?_ (beta_le_loss A f)⟩
  rw [← violations_card, ← hc]
  exact Finset.card_le_card hf

/-- Number of unordered, distinct and nonadjacent pairs. -/
noncomputable def gamma : ℕ := gaps A Finset.univ / 2

theorem twice_gamma : 2 * gamma A = gaps A Finset.univ := by
  classical
  have even_gaps (s : Finset V) : 2 * (gaps A s / 2) = gaps A s := by
    induction s using Finset.induction_on with
    | empty => simp [gaps]
    | @insert v s hn ih =>
      have hd : Disjoint ({v} : Finset V) s := by simp [hn]
      have hzero : gaps A {v} = 0 := by simp [gaps, missing]
      rw [← Finset.singleton_union, CSS.gaps_union A hd, hzero]
      omega
  exact even_gaps _

theorem css_feedback {A : V → V → Prop} (ho : Oriented A) (ht : ¬ Triangle A) :
    beta A ≤ gamma A := by
  obtain ⟨f,hf⟩ := CSS.css_order ho ht Finset.univ
  have h := beta_le_loss A f
  rw [← twice_gamma] at hf
  omega

theorem feedback_lower {A : V → V → Prop} [Nonempty V] {d : ℕ} (ho : Loopless A)
    (hd : MinOut A d) : d * (d + 1) ≤ 2 * beta A := by
  obtain ⟨f,hf⟩ := beta_optimal_ranking A
  rw [← hf]
  exact CSS.loss_lower f Finset.univ ho Finset.univ_nonempty (fun x _ => hd x)

end Chc
