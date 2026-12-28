import CaccettaHaggkvistFlagAlgebraSystems.ChcDensity
import CaccettaHaggkvistFlagAlgebraSystems.ChcScore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem avoid_root (ho : Oriented A) (ht : ¬ Triangle A) {x w v : V}
    (h : A x w) (h' : A w v) : mark A x v ≠ .back :=
  fun e => ht ⟨x,w,v,h,h',(back_iff ho).mp e⟩

theorem triple_supply (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical num den A s)
    {x y z : V} (hx : x ∈ s) (hy : A y x) (hz : A z x) :
    0 ≤ ∑ w ∈ s, supply (mark A x w) (mark A y w) (mark A z w) := by
  let t := s.filter fun w =>
    mark A x w = .arrow ∧ mark A y w = .arrow ∧ mark A z w = .arrow
  let u := s.filter fun w =>
    mark A x w ≠ .back ∧ mark A y w ≠ .back ∧ mark A z w ≠ .back
  have hts : t ⊂ s := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact ho.loopless x (arrow_iff.mp (Finset.mem_filter.mp (h hx)).2.1)
  have htu : t ⊆ u := by
    intro w hw
    obtain ⟨hw,h1,h2,h3⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, by simp [h1,h2,h3]⟩
  have hsafe : ∀ w ∈ t, localOut A s w ⊆ u := by
    intro w hw v hv
    obtain ⟨_,h1,h2,h3⟩ := Finset.mem_filter.mp hw
    obtain ⟨hv,hwv⟩ := mem_localOut.mp hv
    exact Finset.mem_filter.mpr ⟨hv, avoid_root ho ht (arrow_iff.mp h1) hwv,
      avoid_root ho ht (arrow_iff.mp h2) hwv, avoid_root ho ht (arrow_iff.mp h3) hwv⟩
  have hbase : localOut A s x ⊆ u := by
    intro v hv
    obtain ⟨hv,hxv⟩ := mem_localOut.mp hv
    exact Finset.mem_filter.mpr ⟨hv, (back_iff ho).not.mpr (ho hxv),
      avoid_root ho ht hy hxv, avoid_root ho ht hz hxv⟩
  simp only [supply, Finset.sum_sub_distrib, sum_const_on, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm _ den]
  exact common_bound den_pos.le hc hts htu hsafe ⟨x,hx,hbase⟩

theorem triple_nonneg (ho : Oriented A) (ht : ¬ Triangle A) (hc : Critical num den A s)
    {x : V} (hx : x ∈ s) (y z : V) :
    0 ≤ ∑ w ∈ s, indTerm (mark A x y) (mark A x z) (mark A x w)
      (mark A y z) (mark A y w) (mark A z w) := by
  by_cases h : mark A x y = .back ∧ mark A x z = .back
  · simp only [indTerm, h, and_self, ↓reduceIte, ← Finset.mul_sum]
    exact mul_nonneg (mul_nonneg den_pos.le (Int.natCast_nonneg _))
      (triple_supply ho ht hc hx ((back_iff ho).mp h.1) ((back_iff ho).mp h.2))
  · simp [indTerm,h]

theorem degree_nonneg (hd : Dense num den A s) {x : V} (hx : x ∈ s) (y z : V) :
    0 ≤ ∑ w ∈ s, degreeTerm (mark A x y) (mark A x z) (mark A x w) (mark A y z) := by
  classical
  simp only [degreeTerm, arrow_iff, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_const_on, Finset.sum_const, nsmul_eq_mul]
  apply mul_nonneg (mul_nonneg den_pos.le (Int.natCast_nonneg _))
  rw [mul_comm _ den, mul_comm _ num]
  exact sub_nonneg.mpr (hd x hx)

end Chc
