import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Smith

/-- Logarithm of the kernel size, with one exponent per input coordinate. -/
def mass (r : ℕ) (e : List ℕ) := (e.map (min r)).sum

def layers (r : ℕ) (e : List ℕ) := (e.filter (fun a => r < a)).length

theorem increment (r : ℕ) (e : List ℕ) :
    mass (r+1) e = mass r e + layers r e := by
  induction e with
  | nil => rfl
  | cons a l ih =>
    by_cases h : r < a
    · simp [mass,layers] at ih
      simp [mass,layers,h]
      omega
    · simp [mass,layers] at ih
      simp [mass,layers,h]
      omega

theorem level_recovery {a b : List ℕ} (r : ℕ)
    (h : mass (r+1) a = mass (r+1) b) (g : mass r a = mass r b) :
    layers r a = layers r b := by
  rw [increment,increment,g] at h
  exact Nat.add_left_cancel h

theorem one_level_bound (r : ℕ) (e : List ℕ) :
    mass (r+1) e ≤ (r+1) * mass 1 e := by
  induction e with
  | nil => simp [mass]
  | cons a l ih =>
    cases a with
    | zero => simpa [mass] using ih
    | succ a =>
      simp [mass] at ih
      simp [mass, Nat.mul_add]
      omega

def pref (e : List ℕ) (j : ℕ) := (e.take j).sum

theorem next_entry {a b : List ℕ} {j : ℕ} (ha : j < a.length) (hb : j < b.length)
    (lo : pref a j ≤ pref b j) (hi : pref b (j+1) ≤ pref a (j+1)) :
    b[j] ≤ a[j] := by
  unfold pref at *
  rw [List.take_succ_eq_append_getElem hb,List.take_succ_eq_append_getElem ha] at hi
  simp only [List.sum_append,List.sum_singleton] at hi
  omega

theorem entry_recovery {a b : List ℕ} {j : ℕ} (ha : j < a.length) (hb : j < b.length)
    (lo : pref a j = pref b j) (hi : pref b (j+1) = pref a (j+1)) :
    b[j] = a[j] :=
  Nat.le_antisymm (next_entry ha hb (by omega) (by omega)) (next_entry hb ha (by omega) (by omega))

/-- Clipping the diagonal is the min-plus recurrence for adjoining a scalar block. -/
theorem clipped_step (r x a : ℕ) :
    min (x+r) (x+a) = x + min r a := by omega

theorem clipped_sorted (r : ℕ) (l h : List ℕ) (hl : ∀ a ∈ l, a ≤ r)
    (hh : ∀ a ∈ h, r ≤ a) :
    mass r (l ++ h) = l.sum + h.length * r := by
  have eq : l.map (min r) = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, min_eq_right (hl a (by simp)), ih (fun b hb => hl b (by simp [hb]))]
  have eh : (h.map (min r)).sum = h.length * r := by
    induction h with
    | nil => simp
    | cons a h ih =>
      rw [List.map_cons, List.sum_cons, min_eq_left (hh a (by simp)),
        ih (fun b hb => hh b (by simp [hb])), List.length_cons, Nat.succ_mul, Nat.add_comm]
  simp [mass,eq,eh]

theorem clipped_upper (r : ℕ) (l h : List ℕ) :
    mass r (l ++ h) ≤ l.sum + h.length * r := by
  have hl : (l.map (min r)).sum ≤ l.sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact Nat.add_le_add (min_le_right _ _) ih
  have hh : (h.map (min r)).sum ≤ h.length * r := by
    induction h with
    | nil => simp
    | cons a h ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (min_le_left _ _) ih
  simpa only [mass,List.map_append,List.sum_append] using Nat.add_le_add hl hh

/-- Count separated exceptional residue classes by the levels that detect them. -/
theorem gap_bound (r : ℕ) (a : ℕ → ℕ) (d : ℕ)
    (ha : ∀ i < d, a i < r) (hs : ∀ i, i+1 < d → a i + 2 ≤ a (i+1)) :
    d ≤ (r+1)/2 := by
  have e : ∀ i, i < d → 2*i ≤ a i := by
    intro i
    induction i with
    | zero => intro; omega
    | succ i ih =>
      intro h
      have := hs i h
      have := ih (by omega)
      omega
  cases d with
  | zero => omega
  | succ n =>
    have := e n (by omega)
    have := ha n (by omega)
    omega

theorem cross_gap {u v x y a b : ℕ} (h : u+v=a) (k : x+y=b)
    (left : a < u+y) (right : a < x+v) : a+2 ≤ b := by omega

end Smith

end HigherOrderTwists
