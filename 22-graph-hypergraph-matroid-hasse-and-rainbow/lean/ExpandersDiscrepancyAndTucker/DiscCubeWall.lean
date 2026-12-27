module
public import ExpandersDiscrepancyAndTucker.DiscCubeBounds
public import ExpandersDiscrepancyAndTucker.WalkSweep

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Disc

open ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [DecidableEq V] [Fintype V]

lemma toggle_sum (i : V) (f : Signs V → ℝ) : ∑ x, f (toggle i x) = ∑ x, f x :=
  Equiv.sum_comp ((toggle_invol i).toPerm _) f

lemma averageBit_sum (i : V) (f : Signs V → ℝ) : ∑ x, averageBit i f x = ∑ x, f x := by
  unfold averageBit
  rw [← sum_div,sum_add_distrib,toggle_sum]; ring

def edgeCost (f : Signs V → ℝ) (i : V) := ∑ x, (f x - f (toggle i x))^2

lemma averageBit_energy (i : V) (f : Signs V → ℝ) :
    4 * size f = 4 * size (averageBit i f) + edgeCost f i := by
  have s := toggle_sum i (fun x => f x ^ 2)
  calc
    _ = ∑ x, (2 * f x ^ 2 + 2 * f (toggle i x) ^ 2) := by
      unfold size; rw [sum_add_distrib, ← mul_sum, ← mul_sum, s]; ring
    _ = _ := by
      unfold size edgeCost averageBit
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring

lemma averageBit_shortens (i j : V) (f : Signs V → ℝ) :
    edgeCost (averageBit i f) j ≤ edgeCost f j := by
  let d (x : Signs V) := f x - f (toggle j x)
  calc
    _ ≤ ∑ x, (d x ^ 2 + d (toggle i x) ^ 2) / 2 := by
      apply sum_le_sum
      intro x _
      have e : averageBit i f x - averageBit i f (toggle j x) = (d x + d (toggle i x)) / 2 := by
        unfold averageBit d
        rw [toggle_comm i j]; ring
      rw [e]
      nlinarith [sq_nonneg (d x - d (toggle i x))]
    _ = edgeCost f j := by
      rw [← sum_div, sum_add_distrib, toggle_sum i (fun x => d x ^ 2)]
      change ((∑ x, d x ^ 2) + _) / 2 = ∑ x, d x ^ 2
      ring

/-- The product variance inequality, with sharp constant, in counting measure. -/
theorem cube_variance (U : Finset V) (f : Signs V → ℝ) (hz : ∑ x, f x = 0)
    (supp : ∀ x y, (∀ j ∈ U, x j = y j) → f x = f y) :
    4 * size f ≤ ∑ j ∈ U, edgeCost f j := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    have zero (x : Signs V) : f x = 0 := by
      have e : ∑ y : Signs V, f x = 0 := (sum_congr rfl (fun y _ => supp x y (by simp))).trans hz
      simpa [Fintype.card_ne_zero] using e
    simp [size,zero]
  | @insert i U hi ih =>
    have b := ih (averageBit i f) ((averageBit_sum i f).trans hz) (averageBit_supp hi supp)
    rw [averageBit_energy i, sum_insert hi, add_comm]
    exact add_le_add_right (b.trans (sum_le_sum fun j _ => averageBit_shortens i j f)) _

open ExpandersDiscrepancyAndTucker.Walk.Chain
variable (V) [Nonempty V]

/-- Uniformly choose one coordinate and flip it. -/
def cubeWalk : Chain (Signs V) where
  w x y := ∑ i, if toggle i x = y then 1 / (Fintype.card V : ℝ) else 0
  nn x y := sum_nonneg fun _ _ => by split <;> positivity
  sym x y := sum_congr rfl fun i _ => by
    simp only [show toggle i x = y ↔ toggle i y = x from
      (toggle_invol i).eq_iff.trans eq_comm]
  row x := by
    rw [sum_comm]
    simp [Fintype.card_ne_zero]

lemma cube_step (x : Signs V) (f : Signs V → ℝ) :
    (cubeWalk V).step f x = (∑ i, f (toggle i x)) / Fintype.card V := by
  simp only [step, cubeWalk, sum_mul]
  rw [sum_comm, sum_div]
  simp [div_eq_mul_inv,mul_comm]

lemma cube_energy (f : Signs V → ℝ) :
    (cubeWalk V).dirichlet f = (∑ i, edgeCost f i) / Fintype.card V := by
  unfold dirichlet
  change ∑ x, (cubeWalk V).step (fun y => (f x - f y)^2) x = _
  simp_rw [cube_step]
  rw [← sum_div,sum_comm]
  rfl

theorem cube_gap_lower :
    (cubeWalk V).GapBound (2 / Fintype.card V) := by
  intro f hz
  rw [cube_energy, show 2 * (2 / (Fintype.card V : ℝ)) * size f =
    4 * size f / Fintype.card V by ring]
  exact div_le_div_of_nonneg_right
    (cube_variance univ f hz (fun _ _ h => congrArg f (funext fun i => h i (mem_univ i))))
    (Nat.cast_nonneg _)

variable {V}

def halfSpace (i : V) := univ.filter fun x : Signs V => x i = true

omit [Nonempty V] in
lemma halfSpace_card (i : V) : 2 * (halfSpace i).card = Fintype.card (Signs V) := by
  have e : (halfSpace i).card = (halfSpace i)ᶜ.card := by
    refine card_bij' (fun x _ => toggle i x) (fun x _ => toggle i x)
      ?_ ?_ (fun x _ => toggle_invol i x) (fun x _ => toggle_invol i x)
    · intro x hx; simpa [halfSpace, toggle] using hx
    · intro x hx; simpa [halfSpace, toggle] using hx
  rw [two_mul, ← card_add_card_compl (halfSpace i), ← e]

/-- A coordinate is a nonconstant eigenfunction with the optimal gap. -/
theorem cube_eigen (i : V) :
    let f : Signs V → ℝ := fun x => bit (x i)
    f ≠ 0 ∧ (∑ x, f x) = 0 ∧
    ∀ x, (cubeWalk V).step f x = (1 - 2 / Fintype.card V) * f x := by
  let f (x : Signs V) := bit (x i)
  have neg (x : Signs V) : f (toggle i x) = -f x := by
    simp only [toggle, f, ↓reduceIte]
    cases x i <;> norm_num [bit]
  refine ⟨?_,?_,?_⟩
  · intro bad
    have e := congrFun bad (fun _ => true)
    norm_num [bit] at e
  · have e := toggle_sum i f
    simp_rw [neg, sum_neg_distrib] at e
    change ∑ x, f x = 0
    linarith
  · intro x
    have e (j : V) : f (toggle j x) = f x - (if i = j then 2 * f x else 0) := by
      by_cases hj : i = j
      · subst j; simp only [neg, ↓reduceIte]; ring
      · simp [f, toggle, hj]
    change (cubeWalk V).step f x = (1 - 2 / Fintype.card V) * f x
    rw [cube_step]
    simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,
      nsmul_eq_mul,card_univ]
    have hp : (Fintype.card V : ℝ) ≠ 0 := by positivity
    field_simp

lemma halfSpace_flow (i : V) :
    (cubeWalk V).flow (halfSpace i) (halfSpace i)ᶜ =
      (1 / Fintype.card V : ℝ) * (halfSpace i).card := by
  have h (x : Signs V) (hx : x ∈ halfSpace i) :
      (cubeWalk V).step (flag (halfSpace i)ᶜ) x = 1 / Fintype.card V := by
    have hx' := (mem_filter.mp hx).2
    have e (j : V) : flag (halfSpace i)ᶜ (toggle j x) = if i = j then 1 else 0 := by
      by_cases hj : i = j
      · subst j; simp [halfSpace,flag,toggle,hx']
      · simp [halfSpace,flag,toggle,hx',hj]
    rw [cube_step]; simp [e]
  unfold flow dot
  simp only [flag, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  change ∑ x ∈ halfSpace i, (cubeWalk V).step (flag (halfSpace i)ᶜ) x = _
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_comm]

variable (V)

/-- The lower Cheeger estimate is attained in every positive cube dimension. -/
theorem cube_sharp :
    (cubeWalk V).gap = 2 / Fintype.card V ∧
    (cubeWalk V).conductance = 1 / Fintype.card V := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have small := halfSpace_card i
  have pos : 0 < ((halfSpace i).card : ℝ) := by
    have b : 0 < Fintype.card (Signs V) := Fintype.card_pos
    exact_mod_cast (show 0 < (halfSpace i).card by omega)
  have upper := (cubeWalk V).cut_attained _ small.le
  rw [halfSpace_flow] at upper
  have high := le_of_mul_le_mul_right upper pos
  have low : 2 / (Fintype.card V : ℝ) ≤ (cubeWalk V).gap :=
    le_csSup (cubeWalk V).gap_bdd (cube_gap_lower V)
  have che := (cubeWalk V).cheeger.1
  have eq : 2 / (Fintype.card V : ℝ) = 2 * (1 / (Fintype.card V : ℝ)) := by ring
  rw [eq] at low ⊢
  constructor <;> linarith

theorem cube_sharp_dim (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    Fintype.card (Signs (Fin n)) = 2 ^ n ∧
      (cubeWalk (Fin n)).gap = 2 / n ∧ (cubeWalk (Fin n)).conductance = 1 / n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨by simp [Signs],by simpa using cube_sharp (Fin n)⟩

end ExpandersDiscrepancyAndTucker.Disc
