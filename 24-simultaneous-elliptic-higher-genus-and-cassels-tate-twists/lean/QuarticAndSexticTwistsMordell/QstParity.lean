module
public import QuarticAndSexticTwistsMordell.QstSigns
public import QuarticAndSexticTwistsMordell.QstQuarticMaps
public import QuarticAndSexticTwistsMordell.QstSexticPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

variable {G : Type} [AddCommGroup G] {r : ℕ} {w : ℤ}

theorem parity_iff (H : StrongBSD G w r) : w = -1 ↔ Odd r := by
  rw [H.functionalEquation, ← H.rankEq, neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤ) ≠ 1)]

theorem negative_sign (H : StrongBSD G w r) (hs : w = -1) :
    1 ≤ r ∧ ∃ P : G, ¬ IsOfFinAddOrder P := by
  obtain ⟨j, hj⟩ := (parity_iff H).mp hs
  have hr : 0 < r := by omega
  obtain ⟨P, hP⟩ := H.lattice.onto (fun _ => 1)
  refine ⟨hr, P, fun h => ?_⟩
  have he := (H.lattice.kernel P).mpr h
  rw [hP] at he
  exact one_ne_zero (congrFun he ⟨0, hr⟩ : (1 : ℤ) = 0)

theorem quartic_negative {D : ℤ} (h : PowerFree 4 D)
    (B : StrongBSD (qCurve D).Point (quarticSign D) r)
    (hs : quarticSign D = -1) :
    D ≠ 0 ∧ 1 ≤ r ∧ ∃ P : (qCurve D).Point, ¬ IsOfFinAddOrder P :=
  ⟨h.1, negative_sign B hs⟩

theorem sextic_negative {k : ℤ} (h : PowerFree 6 k)
    (B : StrongBSD (sCurve k).Point (sexticSign k) r) (hs : sexticSign k = -1) :
    k ≠ 0 ∧ 1 ≤ r ∧ ∃ P : (sCurve k).Point, ¬ IsOfFinAddOrder P :=
  ⟨h.1, negative_sign B hs⟩

theorem quartic_density (s : ℕ → Finset ℤ) (rank : ℤ → ℕ)
    (hf : ∀ B, ∀ d ∈ s B, PowerFree 4 d)
    (H : ∀ d, PowerFree 4 d → StrongBSD (qCurve d).Point (quarticSign d) (rank d))
    (δ : ℝ) (stats : SignStatistics s quarticSign δ) :
    Filter.Tendsto (fun B => (((s B).filter fun d => Odd (rank d)).card : ℝ) /
      ((s B).card : ℝ)) Filter.atTop (nhds δ) := by
  refine Filter.Tendsto.congr' ?_ stats
  apply Filter.Eventually.of_forall
  intro B
  have he : (s B).filter (fun d => quarticSign d = -1) =
      (s B).filter (fun d => Odd (rank d)) :=
    Finset.filter_congr (fun d hd => parity_iff (H d (hf B d hd)))
  simp only [frequency, he]

end QuarticAndSexticTwistsMordell
