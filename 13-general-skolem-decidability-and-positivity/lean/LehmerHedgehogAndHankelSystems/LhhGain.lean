module
public import LehmerHedgehogAndHankelSystems.LhhInterfaces
public import LehmerHedgehogAndHankelSystems.LhhHankelBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

theorem net_gain_iff (f : PowerSeries ℚ) : NetGain f ↔ IsRational f := by
  constructor
  · rintro ⟨S,ε,r,hS,hε,h⟩
    apply (kronecker_iff f).mpr
    refine ⟨r+1, ?_⟩
    intro N hN
    by_contra hd
    have he := h N (by omega) hd
    change ε * (N : ℝ)^2 ≤ -Real.log |((hankel N f).det : ℝ)| +
        (∑ p ∈ S, (padicValRat p (hankel N f).det : ℝ) * Real.log p) -
        outsideLog S (hankel N f).det.den at he
    rw [rational_balance hd hS] at he
    have hn : 0 < N := by omega
    exact (show 0 < ε * (N : ℝ)^2 by positivity).not_ge
      (he.trans (neg_nonpos.mpr (outsideLog_nonneg _ _)))
  intro hf
  obtain ⟨r,hr⟩ := (kronecker_iff f).mp hf
  exact ⟨∅,1,r,by simp,zero_lt_one, fun N h hd => (hd (hr N h)).elim⟩

theorem budget_net_gain (f : PowerSeries ℚ) : Budget f ↔ NetGain f :=
  (budget_iff f).trans (net_gain_iff f).symm

theorem gap_from_net_gain {c : ℝ} (hc : 1 < c) {F : Polynomial ℤ → PowerSeries ℚ}
    (h : GapInput c F) : LehmerGap c := by
  refine ⟨hc, ?_⟩
  intro P hp
  by_contra! hlt
  obtain ⟨hn,hg⟩ := h P hp hlt
  obtain ⟨r,hr⟩ := (kronecker_iff _).mp ((net_gain_iff _).mp hg)
  obtain ⟨N,hN,hne⟩ := hn r
  exact hne (hr N hN)

theorem gap_input_iff {c : ℝ} (hc : 1 < c) (F : Polynomial ℤ → PowerSeries ℚ) :
    GapInput c F ↔ LehmerGap c := by
  refine ⟨gap_from_net_gain hc, ?_⟩
  exact fun h P hp ht => (ht.not_ge (h.2 P hp)).elim

#print axioms net_gain_iff
#print axioms budget_net_gain
#print axioms gap_from_net_gain
#print axioms gap_input_iff

end LehmerHedgehogAndHankelSystems

