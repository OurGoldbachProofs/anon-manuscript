import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PeriodicWindows

variable {V : Type*}

/-- Edge products in the normalized graph, with zero standing for an absent edge. -/
inductive Walk (w : V → V → ℚ) : V → V → ℚ → Prop where
  | edge (i j : V) : Walk w i j (w i j)
  | join {i j k : V} {a b : ℚ} : Walk w i j a → Walk w j k b → Walk w i k (a*b)

def cycles (w : V → V → ℚ) : Prop := ∀ i a, Walk w i i a → a ≤ 1

def balanced (w : V → V → ℚ) : Prop :=
  ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i j, w i j * x j ≤ x i

theorem walkBound {w : V → V → ℚ} {i j : V} {a : ℚ}
    (hn : ∀ u v, 0 ≤ w u v) (h : Walk w i j a)
    {x : V → ℚ} (he : ∀ u v, w u v * x v ≤ x u) :
    0 ≤ a ∧ a * x j ≤ x i := by
  induction h with
  | edge u v => exact ⟨hn u v, he u v⟩
  | join _ _ h₁ h₂ =>
    rw [mul_assoc]
    exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul_of_nonneg_left h₂.2 h₁.1).trans h₁.2⟩

def bypass (w : V → V → ℚ) (v i j : V) : ℚ := max (w i j) (w i v * w v j)

theorem expand {w : V → V → ℚ} {v i j : V} {a : ℚ}
    (h : Walk (bypass w v) i j a) : Walk w i j a := by
  induction h with
  | edge u t =>
    unfold bypass
    rcases le_total (w u t) (w u v * w v t) with h | h
    · rw [max_eq_right h]
      exact .join (.edge u v) (.edge v t)
    · rw [max_eq_left h]
      exact .edge u t
  | join _ _ h₁ h₂ => exact .join h₁ h₂

/-- Eliminate one source at a time. Every retained row also controls the path
    through the eliminated vertex, so increasing its potential is harmless. -/
theorem weightsOn [Fintype V] (s : Finset V) (w : V → V → ℚ)
    (hn : ∀ i j, 0 ≤ w i j) (hc : cycles w) :
    ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i ∈ s, ∀ j, w i j * x j ≤ x i := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    simp
  | @insert v s hv ih =>
    have hn' (i j : V) : 0 ≤ bypass w v i j := (hn i j).trans (le_max_left _ _)
    have hc' : cycles (bypass w v) := fun i a h => hc i a (expand h)
    obtain ⟨x,hx,hs⟩ := ih _ hn' hc'
    obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (fun j => w v j * x j)
      ⟨v, Finset.mem_univ v⟩
    let r := max (x v) (w v t * x t)
    have hr : 0 < r := (hx v).trans_le (le_max_left _ _)
    refine ⟨fun i => if i = v then r else x i, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact hr
      · exact hx i
    intro i hi j
    dsimp only
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [ite_eq_left rfl]
      split
      · subst j
        exact (mul_le_mul_of_nonneg_right (hc i _ (.edge i i)) hr.le).trans (one_mul r).le
      · exact (ht j (Finset.mem_univ j)).trans (le_max_right _ _)
    · have hne : i ≠ v := fun h => hv (h ▸ hi)
      rw [ite_eq_right hne]
      split
      · subst j
        unfold r
        rcases le_total (x v) (w v t * x t) with h | h
        · rw [max_eq_right h, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (hx t).le).trans (hs i hi t)
        · rw [max_eq_left h]
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx v).le).trans (hs i hi v)
      · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx j).le).trans (hs i hi j)

theorem balancedIffCycles [Fintype V] {w : V → V → ℚ}
    (hn : ∀ i j, 0 ≤ w i j) : balanced w ↔ cycles w := by
  constructor
  · rintro ⟨x,hx,he⟩ i a h
    apply le_of_mul_le_mul_right _ (hx i)
    simpa only [one_mul] using (walkBound hn h he).2
  · intro hc
    obtain ⟨x,hx,hs⟩ := weightsOn Finset.univ w hn hc
    exact ⟨x,hx,fun i => hs i (Finset.mem_univ i)⟩

theorem repeatWalk {w : V → V → ℚ} {i : V} {a : ℚ}
    (h : Walk w i i a) (n : ℕ) : Walk w i i (a^(n+1)) := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using h
  | succ n ih =>
    rw [pow_succ]
    exact .join ih h

theorem failureWitness [Fintype V] {w : V → V → ℚ}
    (hn : ∀ i j, 0 ≤ w i j) (hf : ¬balanced w) :
    ∃ i a, 1 < a ∧ ∀ n : ℕ, Walk w i i (a^(n+1)) := by
  classical
  have h : ¬cycles w := fun h => hf ((balancedIffCycles hn).mpr h)
  unfold cycles at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨a,ha⟩ := not_forall.mp hi
  have hwalk : Walk w i i a := by
    by_contra hnw
    exact ha (fun hw => False.elim (hnw hw))
  exact ⟨i,a,lt_of_not_ge (fun he => ha (fun _ => he)),repeatWalk hwalk⟩

/-- A free jump by b multiplies the raw degree by d and does not alter
    the comparison between a path and the reference growth rate. -/
theorem liftThreshold (p d b s r : ℕ) (hd : 0 < d) :
    (p*d^r)^b ≤ d^(s+b*r) ↔ p^b ≤ d^s := by
  rw [mul_pow, pow_add, Nat.mul_comm b r, pow_mul d r b]
  exact mul_le_mul_iff_left₀ (Nat.pow_pos (Nat.pow_pos hd))

theorem strictGain (p d b s : ℕ) (h : d^s < p^b) (n : ℕ) :
    d^(s*(n+1)) < (p^(n+1))^b := by
  rw [pow_mul, ← pow_mul p, Nat.mul_comm (n+1) b, pow_mul p]
  exact Nat.pow_lt_pow_left h (Nat.succ_ne_zero _)

#print axioms walkBound
#print axioms expand
#print axioms weightsOn
#print axioms balancedIffCycles
#print axioms repeatWalk
#print axioms failureWitness
#print axioms liftThreshold
#print axioms strictGain
end PeriodicWindows
