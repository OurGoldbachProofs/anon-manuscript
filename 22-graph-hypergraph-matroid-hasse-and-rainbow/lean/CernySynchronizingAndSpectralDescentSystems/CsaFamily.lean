import CernySynchronizingAndSpectralDescentSystems.CsaCore
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

def cycleStep (n : ℕ) (x : Fin (n+1)) : Fin (n+1) :=
  ⟨(x.val+1) % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def foldStep (n : ℕ) (x : Fin (n+1)) : Fin (n+1) :=
  if x.val = n then 0 else x

def family (n : ℕ) : DFA (Fin (n+1)) Bool :=
  ⟨fun b => if b then foldStep n else cycleStep n⟩

def turns : List Bool → ℕ
  | [] => 0
  | false :: w => turns w + 1
  | true :: w => turns w

def advances {n : ℕ} : List Bool → Fin (n+1) → ℕ
  | [], _ => 0
  | false :: w, x => advances w (cycleStep n x)
  | true :: w, x => advances w (foldStep n x) + if x.val = n then 1 else 0

theorem trajectory {n : ℕ} (w : List Bool) (x : Fin (n+1)) :
    turns w + advances w x ≤ w.length ∧
    n * advances w x + (act (family n) w x).val ≤ x.val + turns w ∧
    (act (family n) w x).val = (x.val + (turns w + advances w x)) % (n+1) := by
  induction w generalizing x with
  | nil =>
    simp [act, turns, advances, Nat.mod_eq_of_lt x.isLt]
  | cons b w ih =>
    rw [act_cons, List.length_cons]
    cases b with
    | false =>
      have h := ih (cycleStep n x)
      change _ ∧ n * _ + (act (family n) w (cycleStep n x)).val ≤ _ ∧
        (act (family n) w (cycleStep n x)).val = _
      simp only [turns, advances]
      have hl : (cycleStep n x).val ≤ x.val + 1 := Nat.mod_le _ _
      refine ⟨by omega, by omega, ?_⟩
      rw [h.2.2]
      unfold cycleStep
      rw [Nat.mod_add_mod]
      congr 1
      omega
    | true =>
      change _ ∧ n * _ + (act (family n) w (foldStep n x)).val ≤ _ ∧
        (act (family n) w (foldStep n x)).val = _
      by_cases h : x.val = n
      · simp only [turns, advances, foldStep, h, ↓reduceIte, Nat.mul_add, Nat.mul_one]
        have z := ih 0
        simp only [Fin.val_zero, Nat.zero_add] at z
        refine ⟨by omega, by omega, ?_⟩
        rw [z.2.2, show n + (turns w + (advances w (0 : Fin (n+1)) + 1)) =
          turns w + advances w (0 : Fin (n+1)) + (n+1) by omega, Nat.add_mod_right]
      · simp only [turns, advances, foldStep, h, ↓reduceIte, Nat.add_zero]
        exact ⟨(ih x).1.trans (Nat.le_succ _), (ih x).2⟩

theorem many_advances {n : ℕ} {w : List Bool} (h : Resets (family n) w) :
    ∃ x : Fin (n+1), n ≤ advances w x := by
  obtain ⟨y,hy⟩ := h
  by_contra hn
  have small (x : Fin (n+1)) : advances w x < n :=
    Nat.lt_of_not_ge (fun hx => hn ⟨x,hx⟩)
  let f : Fin (n+1) → Fin n := fun x => ⟨_, small x⟩
  have inj : Function.Injective f := by
    intro x z eq
    have ha : advances w x = advances w z := congrArg Fin.val eq
    have hx := (trajectory w x).2.2
    have hz := (trajectory w z).2.2
    rw [hy, ha] at hx
    rw [hy] at hz
    exact Fin.ext ((Nat.ModEq.add_right_cancel' (turns w + advances w z)
      (show Nat.ModEq (n+1) (x.val + (turns w + advances w z))
        (z.val + (turns w + advances w z)) from hx.symm.trans hz)).eq_of_lt_of_lt x.isLt z.isLt)
  have hc := Fintype.card_le_of_injective f inj
  simp at hc

theorem family_lower {n : ℕ} {w : List Bool} (h : Resets (family n) w) :
    n^2 ≤ w.length := by
  obtain ⟨x,hx⟩ := many_advances h
  have ht := trajectory w x
  have hb := Nat.mul_le_mul_left n hx
  rw [Nat.pow_two]
  omega

def sweep (n : ℕ) : List Bool := List.replicate n false ++ [true]

def sweeps (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => sweep n ++ sweeps n k

def targetWord (n : ℕ) := true :: sweeps n (n-1)

theorem rotation_value {n : ℕ} (k : ℕ) (x : Fin (n+1)) :
    (act (family n) (List.replicate k false) x).val = (x.val+k) % (n+1) := by
  induction k generalizing x with
  | zero => exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ k ih =>
    rw [List.replicate_succ, act_cons]
    change (act (family n) _ (cycleStep n x)).val = _
    rw [ih]
    unfold cycleStep
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

theorem sweep_value {n : ℕ} (x : Fin (n+1)) :
    (act (family n) (sweep n) x).val = x.val - 1 := by
  rw [sweep, act_append]
  change (foldStep n (act (family n) (List.replicate n false) x)).val = _
  unfold foldStep
  by_cases hx : x.val = 0
  · simp [rotation_value, hx]
  · have he : (x.val + n) % (n+1) = x.val - 1 := by
      rw [show x.val + n = x.val - 1 + (n+1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [rotation_value, he, show x.val - 1 ≠ n by omega, ↓reduceIte]

theorem sweeps_value {n : ℕ} (k : ℕ) (x : Fin (n+1)) :
    (act (family n) (sweeps n k) x).val = x.val - k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [sweeps, act_append, ih, sweep_value]
    omega

theorem target_resets (n : ℕ) : Resets (family n) (targetWord n) := by
  refine ⟨0, fun x => Fin.ext ?_⟩
  change (act (family n) (sweeps n (n-1)) (foldStep n x)).val = 0
  rw [sweeps_value, foldStep]
  split
  · simp
  · omega

theorem target_length {n : ℕ} (hn : 1 ≤ n) : (targetWord n).length = n^2 := by
  have hl (k : ℕ) : (sweeps n k).length = (n+1)*k := by
    induction k with
    | zero => simp [sweeps]
    | succ k ih =>
      simp only [sweeps, List.length_append, ih, sweep, List.length_replicate, List.length_singleton]
      ring
  rw [targetWord, List.length_cons, hl]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one]
    ring

theorem family_exact {n : ℕ} (hn : 1 ≤ n) : resetLen (family n) = n^2 := by
  obtain ⟨w,hw,hl⟩ := shortest (A := family n) ⟨_,target_resets n⟩
  exact Nat.le_antisymm ((resetLen_le (target_resets n)).trans_eq (target_length hn))
    ((family_lower hw).trans_eq hl)

end CernySynchronizingAndSpectralDescentSystems
