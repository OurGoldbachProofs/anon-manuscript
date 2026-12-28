import VizingCartesianDominationSystems.VcdTwoBudget
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

def OneLayer (n d a m : ℚ) : Prop :=
  0 ≤ m ∧ n ≤ a + m ∧ a ≤ d ∧ m ≤ d

theorem clark_dual {n d a m : ℚ} (h : OneLayer n d a m) : n ≤ 2*d := by
  obtain ⟨_,h1,h2,h3⟩ := h
  linarith

theorem clark_boundary : OneLayer 1 (1/2) (1/2) (1/2) := by norm_num [OneLayer]

def AdditiveLayer (g h d a m : ℚ) : Prop :=
  0 ≤ m ∧ g*h + min g h ≤ a + m ∧ a ≤ d ∧ m ≤ d

theorem additive_dual {g h d a m : ℚ} (ha : AdditiveLayer g h d a m) :
    g*h + min g h ≤ 2*d := by
  obtain ⟨_,h1,h2,h3⟩ := ha
  linarith

theorem additive_boundary (g h : ℚ) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∃ d, AdditiveLayer g h d d d ∧ 2*d = g*h + min g h := by
  refine ⟨(g*h + min g h)/2,⟨div_nonneg (add_nonneg (mul_nonneg hg hh)
    (le_min hg hh)) (by norm_num),by linarith,le_rfl,le_rfl⟩,by ring⟩

theorem additive_limit (p q : ℕ) (h : q < 2*p) :
    ∃ n : ℕ, 0 < n ∧ ∃ d : ℚ, AdditiveLayer n n d d d ∧ q*d < p*(n:ℚ)*n := by
  let n := q+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨d,hd,he⟩ := additive_boundary (n : ℚ) n (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨n,hn,d,hd,?_⟩
  rw [min_self] at he
  have hi : (q : ℚ) + 1 ≤ 2*p := by exact_mod_cast h
  have hh : (n : ℚ) = q + 1 := by simp [n]
  have hj : 0 < (n : ℚ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (n:ℚ)),congrArg (· * (n:ℚ)) hh,
    congrArg ((q:ℚ) * ·) he,hj]

end VizingCartesianDominationSystems
