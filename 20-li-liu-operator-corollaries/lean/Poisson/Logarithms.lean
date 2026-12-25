import Poisson.Events
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Poisson.Logarithms

def partialSum (x : ℚ) (n : ℕ) :=
  ((List.range n).map fun i => 2*x^(2*i+1)/(2*i+1:ℕ)).sum
theorem castSum (x : ℚ) (n : ℕ) :
    (partialSum x n : ℝ) =
      2*∑ i ∈ Finset.range n, (x:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    unfold partialSum at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    simp only [List.map_singleton, List.sum_singleton, Rat.cast_add, ih]
    push_cast
    ring

def upper (x : ℚ) := partialSum x 96 + 2*x^193/(1-x^2)

theorem enclosure (x : ℚ) (hn : 0 ≤ (x:ℝ)) (hl : (x:ℝ) < 1) :
    Real.log ((1+(x:ℝ))/(1-x)) ∈ Set.Icc (partialSum x 96 : ℝ) (upper x : ℝ) := by
  have a := Real.sum_range_le_log_div hn hl 96
  have b := Real.log_div_le_sum_range_add hn hl 96
  constructor
  · rw [castSum]
    linarith only [a]
  · change _ ≤ _ + (x:ℝ)^193/(1-(x:ℝ)^2) at b
    unfold upper
    rw [Rat.cast_add,castSum]
    push_cast
    rw [mul_div_assoc]
    linarith only [b]

def arg (j : ℕ) : ℚ := j/(16-(j:ℚ))
theorem logBounds (j : ℕ) (hj : j < 8) :
    Real.log (8/(8-(j:ℝ))) ∈ Set.Icc
      (partialSum (arg j) 96 : ℝ) (upper (arg j) : ℝ) := by
  have h : (j:ℝ) < 8 := by exact_mod_cast hj
  have ha : ((arg j):ℝ) = (j:ℝ)/(16-(j:ℝ)) := by unfold arg; push_cast; rfl
  have hz : 0 < 16-(j:ℝ) := by linarith
  have m : (arg j:ℝ) < 1 := by rw [ha,div_lt_iff₀ hz]; linarith
  have e := enclosure (arg j) (by rw [ha]; positivity) m
  have z : (1+(arg j:ℝ))/(1-(arg j:ℝ)) = 8/(8-(j:ℝ)) := by
    rw [div_eq_div_iff (by linarith) (by linarith),ha]
    field_simp
    ring
  rwa [z] at e
#print axioms castSum
#print axioms enclosure
#print axioms logBounds
end Poisson.Logarithms
