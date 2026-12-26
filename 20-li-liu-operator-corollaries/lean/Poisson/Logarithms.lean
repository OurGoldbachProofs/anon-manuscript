import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Poisson.Logarithms

def series (x : ℚ) (n : ℕ) :=
  ((List.range n).map fun i => 2*x^(2*i+1)/(2*i+1:ℕ)).sum
theorem castSum (x : ℚ) (n : ℕ) :
    (series x n : ℝ) =
      2*∑ i ∈ Finset.range n, (x:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    unfold series at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    simp only [List.map_singleton, List.sum_singleton, Rat.cast_add, ih]
    push_cast
    ring

def upper (x : ℚ) := series x 160 + 2*x^321/(1-x^2)

theorem enclosure (x : ℚ) (hn : 0 ≤ (x:ℝ)) (hl : (x:ℝ) < 1) :
    Real.log ((1+(x:ℝ))/(1-x)) ∈ Set.Icc (series x 160 : ℝ) (upper x : ℝ) := by
  have a := Real.sum_range_le_log_div hn hl 160
  have b := Real.log_div_le_sum_range_add hn hl 160
  constructor
  · rw [castSum]
    linarith only [a]
  · change _ ≤ _ + (x:ℝ)^321/(1-(x:ℝ)^2) at b
    unfold upper
    rw [Rat.cast_add,castSum]
    push_cast
    rw [mul_div_assoc]
    linarith only [b]

def arg (m j : ℕ) : ℚ := j/(2*(m:ℚ)-(j:ℚ))
theorem logBounds (m j : ℕ) (hj : j < m) :
    Real.log ((m:ℝ)/((m:ℝ)-(j:ℝ))) ∈ Set.Icc
      (series (arg m j) 160 : ℝ) (upper (arg m j) : ℝ) := by
  have h : (j:ℝ) < (m:ℝ) := by exact_mod_cast hj
  have ha : ((arg m j):ℝ) = (j:ℝ)/(2*(m:ℝ)-(j:ℝ)) := by unfold arg; push_cast; rfl
  have hj0 : 0 ≤ (j:ℝ) := by positivity
  have hz : 0 < 2*(m:ℝ)-(j:ℝ) := by linarith
  have hm : (arg m j:ℝ) < 1 := by rw [ha,div_lt_iff₀ hz]; linarith
  have e := enclosure (arg m j) (by rw [ha]; positivity) hm
  have z : (1+(arg m j:ℝ))/(1-(arg m j:ℝ)) = (m:ℝ)/((m:ℝ)-(j:ℝ)) := by
    rw [div_eq_div_iff (by linarith) (by linarith),ha]
    field_simp
    ring
  rwa [z] at e
#print axioms castSum
#print axioms enclosure
#print axioms logBounds
end Poisson.Logarithms
