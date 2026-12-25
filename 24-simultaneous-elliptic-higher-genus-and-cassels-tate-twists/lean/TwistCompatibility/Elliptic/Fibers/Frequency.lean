import TwistCompatibility.Elliptic.Fibers.Cramer

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Submodule
open TwistCompatibility.Upstream.Frequency
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] (D : System ι ο K)

def chartCost (n o : ℕ) := (2 * (n+o) + 2)^n
def cost (n o : ℕ) := 2^n * chartCost n o

theorem degree_cost (I : Finset ι) :
    (1 + 2 * Fintype.card (Indices ο I) + 1) ^ Fintype.card (D.Free I) ≤
      chartCost (Fintype.card ι) (Fintype.card ο) := by
  have hi : I.card ≤ Fintype.card ι := I.card_le_univ
  have hf : (D.upper I).card ≤ Fintype.card ι := (D.upper I).card_le_univ
  simp only [Free, Indices, Fintype.card_sum, Fintype.card_coe, chartCost]
  exact (Nat.pow_le_pow_left (by omega :
    1 + 2 * (I.card + Fintype.card ο) + 1 ≤ 2 * (Fintype.card ι + Fintype.card ο) + 2)
    _).trans (Nat.pow_le_pow_right (by omega) hf)

variable [Fintype K] [CharP K 2]

theorem chart_bound {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (I : Finset ι) (hr : ∀ s, (D.border (g s)).rank = I.card + Fintype.card ο)
    (hf : ∀ s, D.feasible (g s)) (hc : ∀ s, D.Covers I (g s))
    (he : ∀ s, (D.principal I (g s)).det ≠ 0) :
    Fintype.card S ≤ chartCost (Fintype.card ι) (Fintype.card ο) * Fintype.card K ^ I.card := by
  let f : S → ↥I → K := fun s i => g s i
  have hb (y) : Fintype.card {s // f s = y} ≤ chartCost (Fintype.card ι) (Fintype.card ο) := by
    refine le_trans ?_ (D.degree_cost I)
    refine D.fiber_bound I (fun z : {s // f s = y} => g z)
      (hg.comp Subtype.val_injective) (fun z => hr z) (fun z => hf z)
      (fun z => hc z) (fun z => he z) ?_
    exact fun a b i hi => congrFun (a.property.trans b.property.symm) ⟨i,hi⟩
  refine (countByFibers f _ hb).trans ?_
  rw [Fintype.card_fun, Fintype.card_coe, mul_comm]

/-- Count a feasible rank stratum without separating top and bottom pivots.
The output rows are included in every chart and cost no frequency choices. -/
theorem frequency (r : ℕ) (h : Fintype.card ο ≤ r) :
    Nat.card {t // D.stratum r t} ≤
      cost (Fintype.card ι) (Fintype.card ο) * Fintype.card K ^ (r - Fintype.card ο) := by
  let S := {t // D.stratum r t}
  have charts (s : S) : ∃ I : Finset ι, I.card = r - Fintype.card ο ∧
      D.Covers I s.val ∧ (D.principal I s.val).det ≠ 0 := by
    obtain ⟨I,hi,hc,he⟩ := D.choose_chart s.val
    rw [s.property.2] at hi
    exact ⟨I, by omega, hc, he⟩
  choose f hf using charts
  have hb (I) : Fintype.card {s // f s = I} ≤
      chartCost (Fintype.card ι) (Fintype.card ο) * Fintype.card K ^ (r - Fintype.card ο) := by
    cases isEmpty_or_nonempty {s // f s = I} with
    | inl he => simp
    | inr he =>
      obtain ⟨s,hs⟩ := he
      subst I
      rw [← (hf s).1]
      refine D.chart_bound (fun z : {u // f u = f s} => z.val.val)
        (Subtype.val_injective.comp Subtype.val_injective) (f s)
        (fun z => ?_) (fun z => z.val.property.1) (fun z => ?_) (fun z => ?_)
      · rw [z.val.property.2, (hf s).1, Nat.sub_add_cancel h]
      · simpa only [z.property] using (hf z.val).2.1
      · have hz := (hf z.val).2.2
        rwa [z.property] at hz
  rw [Nat.card_eq_fintype_card, cost, mul_assoc]
  simpa only [Fintype.card_finset] using countByFibers f _ hb

end TwistCompatibility.Elliptic.Phase.System
