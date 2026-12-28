import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveScore
import CaccettaHaggkvistFlagAlgebraSystems.ChcTriple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Five

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem four_supply (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical p q A s)
    {x y z v : V} (hx : x ∈ s) (hy : A y x) (hz : A z x) (hv : A v x) :
    0 ≤ ∑ u ∈ s, supply4 (mark A x u) (mark A y u) (mark A z u) (mark A v u) := by
  let t := s.filter fun u =>
    mark A x u = .arrow ∧ mark A y u = .arrow ∧ mark A z u = .arrow ∧ mark A v u = .arrow
  let r := s.filter fun u =>
    mark A x u ≠ .back ∧ mark A y u ≠ .back ∧ mark A z u ≠ .back ∧ mark A v u ≠ .back
  have hts : t ⊂ s := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact ho.loopless x (arrow_iff.mp (Finset.mem_filter.mp (h hx)).2.1)
  have htr : t ⊆ r := by
    intro u hu
    obtain ⟨hu,h1,h2,h3,h4⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu, by simp [h1,h2,h3,h4]⟩
  have hsafe : ∀ u ∈ t, localOut A s u ⊆ r := by
    intro u hu a ha
    obtain ⟨_,h1,h2,h3,h4⟩ := Finset.mem_filter.mp hu
    obtain ⟨ha,hua⟩ := mem_localOut.mp ha
    exact Finset.mem_filter.mpr ⟨ha, avoid_root ho ht (arrow_iff.mp h1) hua,
      avoid_root ho ht (arrow_iff.mp h2) hua, avoid_root ho ht (arrow_iff.mp h3) hua,
      avoid_root ho ht (arrow_iff.mp h4) hua⟩
  have hbase : localOut A s x ⊆ r := by
    intro a ha
    obtain ⟨ha,hxa⟩ := mem_localOut.mp ha
    exact Finset.mem_filter.mpr ⟨ha, (back_iff ho).not.mpr (ho hxa),
      avoid_root ho ht hy hxa, avoid_root ho ht hz hxa, avoid_root ho ht hv hxa⟩
  simp only [supply4, Finset.sum_sub_distrib, sum_const_on, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm _ q]
  exact common_bound q_pos.le hc hts htr hsafe ⟨x,hx,hbase⟩

theorem degree_sum (hd : Dense p q A s) {x : V} (hx : x ∈ s) (a b c e f h : Mark) :
    0 ≤ ∑ u ∈ s, degPart a b c (mark A x u) e f h := by
  classical
  simp only [degPart, arrow_iff, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_const_on, Finset.sum_const, nsmul_eq_mul]
  apply mul_nonneg (Int.natCast_nonneg _)
  rw [mul_comm _ q, mul_comm _ p]
  exact sub_nonneg.mpr (hd x hx)

end Five

end Chc
