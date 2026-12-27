module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmDivision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def target (k : ℕ) := 2 ^ k + quo 3 2 k - 2

def Covers (k s : ℕ) : Prop :=
  ∀ n : ℕ, ∃ xs : List ℕ, xs.length ≤ s ∧ (xs.map (· ^ k)).sum = n

def IdealWaring (k : ℕ) : Prop := IsLeast {s | Covers k s} (target k)

def witness (k : ℕ) := 2 ^ k * quo 3 2 k - 1

theorem witness_bounds (k : ℕ) :
    witness k < 3 ^ k ∧ witness k + 1 = 2 ^ k * quo 3 2 k := by
  have hp := quo_pos (k := k) (v := 2) (u := 3) (by decide) (by decide)
  have h : 0 < 2 ^ k * quo 3 2 k := by positivity
  have ht : 2 ^ k * quo 3 2 k ≤ 3 ^ k := Nat.mul_div_le _ _
  unfold witness
  omega

theorem count_twos {k : ℕ} (hk : 0 < k) (xs : List ℕ)
    (h : (xs.map (· ^ k)).sum < 3 ^ k) :
    ∃ a b : ℕ, (xs.map (· ^ k)).sum = a * 2 ^ k + b ∧ a + b ≤ xs.length := by
  induction xs with
  | nil => exact ⟨0, 0, by simp⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h ⊢
    obtain ⟨a, b, he, hl⟩ := ih (by omega)
    have hx : x < 3 := by
      by_contra! hz
      have := Nat.pow_le_pow_left hz k
      omega
    interval_cases x
    · exact ⟨a, b, by rw [zero_pow hk.ne']; omega, by omega⟩
    · exact ⟨a, b + 1, by rw [one_pow]; omega, by omega⟩
    · exact ⟨a + 1, b, by rw [add_mul, one_mul]; omega, by omega⟩

theorem euler_witness {k : ℕ} (hk : 0 < k) (xs : List ℕ)
    (he : (xs.map (· ^ k)).sum = witness k) : target k ≤ xs.length := by
  obtain ⟨hw, hw'⟩ := witness_bounds k
  obtain ⟨a,b,ha,hl⟩ := count_twos hk xs (he ▸ hw)
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  rw [he] at ha
  rw [mul_comm] at hw'
  have ht : a < quo 3 2 k := by
    by_contra! h
    have := Nat.mul_le_mul_right (2 ^ k) h
    omega
  unfold target
  have hh : a + 1 ≤ quo 3 2 k := ht
  have hp := Nat.mul_le_mul_right (2 ^ k - 1) hh
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one] at hp
  have hc := Nat.mul_le_mul_left (a+1) h2
  have hd := Nat.mul_le_mul_left (quo 3 2 k) h2
  rw [add_mul, one_mul] at hp hc
  omega

theorem euler_lower_bound {k s : ℕ} (hk : 0 < k) (h : Covers k s) : target k ≤ s := by
  obtain ⟨xs,hl,he⟩ := h (witness k)
  exact (euler_witness hk xs he).trans hl

theorem ideal_iff_cover {k : ℕ} (hk : 0 < k) : IdealWaring k ↔ Covers k (target k) :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hs => euler_lower_bound hk hs⟩⟩

end Iwm
