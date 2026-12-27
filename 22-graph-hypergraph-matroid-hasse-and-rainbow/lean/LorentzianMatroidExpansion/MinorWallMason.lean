module
public import LorentzianMatroidExpansion.Inertia
public import LorentzianMatroidExpansion.MinorWallRainbow

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.MinorWall

open Finset

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]

/-- Rank two with parallel classes specified by c and element weights w. -/
def parallel (c : I → C) (w : Vec I) : Kernel I :=
  fun i j => if c i = c j then 0 else w i * w j

def groupMass (c : I → C) (w : Vec I) (b : C) : ℝ :=
  ∑ i, if c i = b then w i else 0

theorem group_total (c : I → C) (w : Vec I) :
    ∑ b, groupMass c w b = ∑ i, w i := by
  unfold groupMass
  rw [sum_comm]
  simp

theorem group_square (c : I → C) (w : Vec I) :
    ∑ b, (groupMass c w b) ^ 2 =
      ∑ i, ∑ j, if c i = c j then w i * w j else 0 := by
  simp only [groupMass, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul, mul_ite, mul_comm (w i), eq_comm (a := c i) (b := c j)]

theorem parallel_form (c : I → C) (w x : Vec I) :
    form (parallel c w) x x =
      (∑ i, w i * x i)^2 - ∑ b, (groupMass c (fun i => w i * x i) b)^2 := by
  rw [group_square]
  simp only [form, parallel, sq, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

theorem parallel_signature (c : I → C) (w : Vec I) : OnePos (parallel c w) := by
  apply one_domination _ w
  · intro x
    rw [parallel_form]
    exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  · intro i j
    simp only [parallel, eq_comm (a := c i) (b := c j), mul_comm (w i)]

/-- Count each unordered independent pair once. -/
def pairs (K : Kernel I) : ℝ := form K (fun _ => 1) (fun _ => 1) / 2

theorem pair_identity (c : I → C) (w : Vec I) :
    2 * pairs (parallel c w) = (∑ i, w i)^2 - ∑ b, groupMass c w b ^ 2 := by
  simp only [pairs, parallel_form, mul_one]
  ring

/-- Mason's inequality at level one with the number of parallel classes as
the sharper parameter. Equality is controlled by their total weights. -/
theorem parallel_mason (c : I → C) (w : Vec I) :
    2 * (Fintype.card C : ℝ) * pairs (parallel c w) ≤
      ((Fintype.card C : ℝ) - 1) * (∑ i, w i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1 : ℝ)) (groupMass c w)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, group_total] at h
  linarith only [h, congrArg (fun z => (Fintype.card C : ℝ) * z) (pair_identity c w)]

theorem uniform_mason [DecidableEq I] (w : Vec I) :
    2 * (Fintype.card I : ℝ) * pairs (parallel id w) ≤
      ((Fintype.card I : ℝ) - 1) * (∑ i, w i)^2 := parallel_mason id w

/-- Distinct colors and distinct cuts of a path with doubled edges
give the two partition Hessians. -/
theorem partition_signatures (w : Vec (Fin 4)) :
    OnePos (parallel (fun i : Fin 4 => (⟨i.val / 2, by omega⟩ : Fin 2)) w) ∧
    OnePos (parallel (fun i : Fin 4 => (⟨i.val % 2, by omega⟩ : Fin 2)) w) :=
  ⟨parallel_signature _ _, parallel_signature _ _⟩

def common (i j : Fin 4) : ℝ :=
  if i.val / 2 ≠ j.val / 2 ∧ i.val % 2 ≠ j.val % 2 then 1 else 0

theorem common_form (x y : Vec (Fin 4)) : form common x y = crossing x y := by
  norm_num [form, common, crossing, Fin.sum_univ_succ]
  ring

theorem common_positive_plane : PositivePlane common plus minus := by
  intro a b hab
  rw [common_form]
  exact positive_plane a b hab

theorem common_not_one : ¬OnePos common := by
  intro h
  have hpos : 0 < form common (fun _ => 1) (fun _ => 1) := by
    rw [common_form]
    norm_num [crossing]
  have hle := h _ plus hpos
  simp only [common_form] at hle
  exact reverse_cauchy_fails.not_ge hle

def uniformFour : Finset (Finset (Fin 4)) := {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}

set_option synthInstance.maxSize 2048 in
theorem uniform_exchange : Exchange uniformFour := by
  unfold Exchange
  decide

def inclined (i : Fin 4) : ℝ := (i.val : ℝ) + 1

theorem uniform_unweighted :
    OnePos (parallel id (fun _ : Fin 4 => 1)) ∧
    pairs (parallel id (fun _ : Fin 4 => 1)) = 6 ∧
    (∑ _i : Fin 4, (1 : ℝ)) ^ 2 = (8 / 3 : ℝ) * 6 := by
  refine ⟨parallel_signature _ _, ?_, ?_⟩ <;>
    norm_num [pairs, form, parallel, Fin.sum_univ_succ]

theorem uniform_weighted :
    OnePos (parallel id inclined) ∧ pairs (parallel id inclined) = 35 ∧
    (∑ i, inclined i) = 10 ∧ (8 / 3 : ℝ) * 35 < 10 ^ 2 := by
  refine ⟨parallel_signature _ _, ?_, ?_, ?_⟩ <;>
    norm_num [pairs, form, parallel, inclined, Fin.sum_univ_succ]

/-- Unit singletons, pair weights two on 01 and 23, one elsewhere. -/
def tilted (i j : Fin 4) : ℝ :=
  if i = j then 0 else if i.val / 2 = j.val / 2 then 2 else 1

theorem tilted_quadratic (x : Vec (Fin 4)) :
    form tilted x x = (∑ i, x i)^2 - (x 0 - x 1)^2 - (x 2 - x 3)^2 := by
  norm_num [form, tilted, Fin.sum_univ_succ]
  ring

theorem tilted_signature : OnePos tilted := by
  apply one_domination _ (fun _ => 1)
  · intro x
    simp only [tilted_quadratic, one_mul]
    exact (sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))
  · intro i j
    simp only [tilted, eq_comm (a := i) (b := j), eq_comm (a := i.val / 2) (b := j.val / 2)]

/-- Even a good top Hessian fails to enforce the independence-count bound
when lower levels and bases are weighted independently. -/
theorem mason_separation :
    OnePos tilted ∧ pairs tilted = 8 ∧
    (∑ _i : Fin 4, (1 : ℝ))^2 = 2 * pairs tilted ∧
    (∑ _i : Fin 4, (1 : ℝ))^2 < (8/3 : ℝ) * pairs tilted := by
  refine ⟨tilted_signature, ?_, ?_, ?_⟩ <;>
    norm_num [pairs, tilted_quadratic, Fin.sum_univ_succ]

end LorentzianMatroidExpansion.MinorWall
