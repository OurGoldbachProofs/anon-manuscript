module
public import BooleanFourierAndSunflowers.CubeStability
public import BooleanFourierAndSunflowers.CubeThreshold

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

theorem char_signed (s : Index n) : Signed (chi s) := by
  intro x
  exact sq_eq_one_iff.mp (chi_sq s x)

theorem char_influence (s : Index n) (i : Fin n) :
    inf (chi s) i = if i ∈ s then 1 else 0 := by
  rw [inf_coef, sum_eq_single_of_mem s (mem_univ _)]
  · simp [coef_chi]
  · intro t _ h
    simp [coef_chi,Ne.symm h]

theorem char_var {s : Index n} (hs : s.Nonempty) : variance (chi s) = 1 := by
  have h := orthogonal s ∅
  simp [hs.ne_empty] at h
  simp [variance, signed_mass (char_signed s), h]

theorem parity (hn : 0 < n) :
    variance (chi (univ : Index n)) = 1 ∧ total (chi (univ : Index n)) = n := by
  have ht : (univ : Index n).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  exact ⟨char_var ht, by simp [total,char_influence]⟩

theorem dictator (i : Fin n) :
    variance (chi {i}) = 1 ∧ total (chi {i}) = 1 ∧
    ∀ j, inf (chi {i}) j = if j = i then 1 else 0 :=
  ⟨char_var (singleton_nonempty _), by simp [total,char_influence], by simp [char_influence]⟩

def origin (n : ℕ) : Point n := fun _ => false
def perturbed (i : Fin n) (x : Point n) :=
  chi {i} x - (if x = origin n then 2 else 0)

@[simp] theorem at_origin (s : Index n) : chi s (origin n) = 1 := by
  simp [chi, origin, sign]

theorem perturbed_signed (i : Fin n) : Signed (perturbed i) := by
  intro x
  by_cases h : x = origin n
  · norm_num [perturbed,h]
  · simpa [perturbed,h] using char_signed {i} x

theorem perturbed_coef (i : Fin n) (s : Index n) :
    coef (perturbed i) s = (if {i} = s then 1 else 0) - 2 / 2^n := by
  unfold coef
  simp only [perturbed, sub_mul, avg_sub, orthogonal]
  simp [avg]

theorem perturbed_tail (i : Fin n) :
    tail (perturbed i) =
      ((univ.filter fun s : Index n => 1 < s.card).card : ℝ) * (2 / 2^n)^2 := by
  rw [tail, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  have he : ({i} : Index n) ≠ s := by
    intro h
    have := (mem_filter.mp hs).2
    simp [← h] at this
  simp [perturbed_coef, he]

theorem perturbed_distance (i : Fin n) :
    distSq (perturbed i) (chi {i}) = 4 / 2^n := by
  have h := distance_char (perturbed_signed i) {i} (c := 1) (Or.inl rfl)
  simp [perturbed_coef] at h
  rw [h]
  ring

theorem perturbed_optimal (i : Fin n) (hn : 2 ≤ n) (s : Index n)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    4 / (2:ℝ)^n ≤ distSq (perturbed i) (fun x => c * chi s x) := by
  rw [distance_char (perturbed_signed i) s hc, perturbed_coef]
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  have he : (2:ℝ) / 2^n ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [h])
  have he' : 4 / (2:ℝ)^n = 2*(2 / 2^n) := by ring
  rw [he']
  rcases hc with e|e <;> rw [e] <;> split <;> linarith only [he]

theorem tail_le_distance (f : Signal n) (s : Index n) (hs : s.card ≤ 1) (c : ℝ) :
    tail f ≤ distSq f (fun x => c * chi s x) := by
  rw [distSq, parseval]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun t : Index n => 1 < t.card) univ) fun _ _ _ => sq_nonneg _)
  refine le_of_eq (sum_congr rfl fun t ht => ?_)
  have hst : s ≠ t := by intro h; exact (not_le.mpr (mem_filter.mp ht).2) (h ▸ hs)
  simp only [coef, sub_mul, avg_sub, mul_assoc, avg_scale, orthogonal,
    ite_eq_right hst, mul_zero, sub_zero]


theorem linear_scale (i : Fin n) (hn : 2 ≤ n) :
    tail (perturbed i) ≤ 4 / 2^n ∧ 4 / 2^n ≤ 60 * tail (perturbed i) := by
  constructor
  · rw [← perturbed_distance i]
    simpa using tail_le_distance (perturbed i) {i} (by simp) 1
  · obtain ⟨s,c,_,hc,h⟩ := fkn (perturbed_signed i)
    exact (perturbed_optimal i hn s hc).trans h

theorem perturbed_three : tail (perturbed (0 : Fin 3)) = 1/4 ∧
    distSq (perturbed (0 : Fin 3)) (chi {0}) = 1/2 := by
  rw [perturbed_tail, perturbed_distance,
    show (univ.filter fun s : Index 3 => 1 < s.card).card = 4 by decide]
  norm_num

theorem non_boolean (i j : Fin n) (hij : i ≠ j) :
    ¬ Signed (pair i j) ∧ tail (pair i j) = 0 ∧
    ∀ (s : Index n) (c : ℝ), c = 1 ∨ c = -1 →
      1 ≤ distSq (pair i j) (fun x => c * chi s x) := by
  refine ⟨fun h => ?_, ?_, fun s c hc => ?_⟩
  · have h₁ := h (origin n)
    norm_num [pair] at h₁
  · apply sum_eq_zero
    intro t ht
    have hh := (mem_filter.mp ht).2
    have hi : ({i} : Index n) ≠ t := by intro e; simp [← e] at hh
    have hj : ({j} : Index n) ≠ t := by intro e; simp [← e] at hh
    unfold pair
    rw [coef_add, coef_chi, coef_chi]
    simp [hi,hj]
  · have he : distSq (pair i j) (fun x => c * chi s x) =
        avg (fun x => (pair i j x)^2 + 1 - 2*c*(pair i j x * chi s x)) := by
      apply avg_congr
      intro x
      change (pair i j x - c * chi s x)^2 = _
      rcases hc with h|h <;> rw [h] <;> linarith only [chi_sq s x]
    rw [he, avg_sub, avg_add, avg_const, avg_scale]
    change 1 ≤ mass (pair i j) + 1 - 2*c*coef (pair i j) s
    rw [pair_mass i j hij]
    unfold pair
    rw [coef_add, coef_chi, coef_chi]
    by_cases hi : ({i} : Index n) = s
    · subst s
      rcases hc with h|h <;> norm_num [Ne.symm hij,h]
    · rcases hc with h|h <;> simp only [ite_eq_right hi,h] <;> split <;> norm_num

end BooleanFourierAndSunflowers.Cube
