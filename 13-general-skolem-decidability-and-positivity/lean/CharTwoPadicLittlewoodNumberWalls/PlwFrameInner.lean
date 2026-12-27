module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameShift
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! Window closure and signed inner-frame laws. -/

namespace Plw

variable {K : Type*} [Field K] {d k : ℕ} {S : ℤ → K} {n : ℤ}

def ratio (u : ℕ → K) : K := u 1 / u 0

def Geometric (u : ℕ → K) (k : ℕ) : Prop :=
  ∀ i ≤ k+1, u i ≠ 0 ∧ u i = u 0 * ratio u ^ i

theorem geometricOfCross {u : ℕ → K} (h : ∀ i < k, u (i+1) ^ 2 = u i * u (i+2))
    (h₀ : u 0 ≠ 0) (h₁ : u 1 ≠ 0) : Geometric u k := by
  have hr : ratio u ≠ 0 := div_ne_zero h₁ h₀
  intro i hi
  have eq : u i = u 0 * ratio u ^ i := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => rw [ratio, pow_one, mul_div_cancel₀ _ h₀]
    | more i ih ih' =>
      have u₀ := ih (by omega)
      have u₁ := ih' (by omega)
      apply mul_left_cancel₀ (show u i ≠ 0 by rw [u₀]; exact mul_ne_zero h₀ (pow_ne_zero _ hr))
      rw [← h i (by omega), u₁, u₀, pow_succ, pow_succ]
      ring
  exact ⟨eq ▸ mul_ne_zero h₀ (pow_ne_zero _ hr), eq⟩

theorem reverseGeometric {u : ℕ → K} (h : Geometric u k) :
    Geometric (fun i => u (k+1-i)) k := by
  apply geometricOfCross
  · intro i hi
    rw [(h (k+1-(i+1)) (by omega)).2, (h (k+1-i) (by omega)).2,
      (h (k+1-(i+2)) (by omega)).2]
    rw [show k+1-i = k+1-(i+2)+2 by omega, show k+1-(i+1) = k+1-(i+2)+1 by omega,
      pow_add, pow_succ]
    ring
  · exact (h _ (by omega)).1
  · exact (h _ (by omega)).1

def edgeA (S : ℤ → K) (d : ℕ) (n : ℤ) (i : ℕ) : K := wall S d (n+i)
def edgeB (S : ℤ → K) (d : ℕ) (n : ℤ) (i : ℕ) : K := wall S (d+i) n
def edgeC (S : ℤ → K) (d : ℕ) (n : ℤ) (k i : ℕ) : K := wall S (d+(k+1-i)) (n+k+1)
def edgeD (S : ℤ → K) (d : ℕ) (n : ℤ) (k i : ℕ) : K := wall S (d+k+1) (n+↑(k+1-i))

/-- The run has two horizontal ends. No assumption on any lower row is needed. -/
def CappedRun (S : ℤ → K) (d : ℕ) (n : ℤ) (k : ℕ) : Prop :=
  0 < k ∧ TopRun S d n k ∧ wall S (d+1) n ≠ 0 ∧ wall S (d+1) (n+k+1) ≠ 0

theorem geomTop (v : 0 < k) (h : TopRun S d n k) : Geometric (edgeA S d n) k := by
  have g : ∀ i < k, edgeA S d n (i+1) ^ 2 = edgeA S d n i * edgeA S d n (i+2) := by
    intro i hi
    cases d with
    | zero => simp [edgeA]
    | succ d =>
      have e := cross S d (n+i+1)
      rw [(h i hi).1, mul_zero, zero_add, add_sub_cancel_right] at e
      simpa [edgeA, add_assoc] using e
  have a : edgeA S d n 1 ≠ 0 := by simpa [edgeA] using (h 0 v).2
  apply geometricOfCross g _ a
  exact left_ne_zero_of_mul (show edgeA S d n 0 * edgeA S d n 2 ≠ 0 by
    rw [← g 0 v]
    exact pow_ne_zero 2 a)

theorem geomLeft (h : CappedRun S d n k) : Geometric (edgeB S d n) k := by
  apply geometricOfCross
  · intro i hi
    have e := cross S (d+i) n
    rw [show wall S (d+i+1) (n+1) = 0 by
          simpa using topRun_square h.2.1 i 0 hi h.1, mul_zero, add_zero] at e
    exact e
  · simpa [edgeA, edgeB] using (geomTop h.1 h.2.1 0 (by omega)).1
  · exact h.2.2.1

theorem geomRight (h : CappedRun S d n k) : Geometric (edgeC S d n k) k := by
  apply reverseGeometric (u := edgeB S d (n+k+1))
  apply geometricOfCross
  · intro i hi
    have e := cross S (d+i) (n+k+1)
    rw [add_sub_cancel_right, show wall S (d+i+1) (n+k) = 0 by
          rw [show n + (k : ℤ) = n + ↑(k-1) + 1 by have := h.1; omega]
          exact topRun_square h.2.1 i (k-1) hi (by have := h.1; omega),
        zero_mul, add_zero] at e
    exact e
  · simpa [edgeA, edgeB, ← add_assoc] using (geomTop h.1 h.2.1 (k+1) le_rfl).1
  · exact h.2.2.2

theorem cornerLaw (h : CappedRun S d n k) :
    edgeA S d n 1 * edgeD S d n k 1 =
      (-1 : K) ^ k * edgeB S d n 1 * edgeC S d n k 1 := by
  simpa [edgeA, edgeD, edgeB, edgeC] using topRun_corner h.2.1

theorem geomBottom (h : CappedRun S d n k) : Geometric (edgeD S d n k) k := by
  apply geometricOfCross
  · intro i hi
    have e := cross S (d+k) (n+↑(k-i))
    have z := topRun_square h.2.1 (k-1) (k-i-1) (by omega) (by omega)
    rw [show d+(k-1)+1 = d+k by omega, show n + ↑(k-i-1) + 1 = n+↑(k-i) by omega] at z
    rw [z, zero_mul, zero_add, mul_comm] at e
    unfold edgeD
    rw [show k+1-(i+1) = k-i by omega, show n + ↑(k+1-i) = n + ↑(k-i) + 1 by omega,
      show n + ↑(k+1-(i+2)) = n + ↑(k-i) - 1 by omega]
    exact e
  · simpa [edgeC, edgeD, ← add_assoc] using (geomRight h 0 (by omega)).1
  · have e := cornerLaw h
    exact right_ne_zero_of_mul (e ▸ mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.2.2.1)
      (geomRight h 1 (by omega)).1)

theorem ratioLaw (h : CappedRun S d n k) :
    ratio (edgeA S d n) * ratio (edgeD S d n k) =
      (-1 : K) ^ k * ratio (edgeB S d n) * ratio (edgeC S d n k) := by
  have a : edgeA S d n 0 = edgeB S d n 0 := by simp [edgeA, edgeB]
  have b : edgeD S d n k 0 = edgeC S d n k 0 := by simp [edgeD, edgeC, ← add_assoc]
  rw [ratio, ratio, ratio, ratio, a, b, div_mul_div_comm, cornerLaw h, ← mul_div_assoc _ (edgeB S d n 1),
    div_mul_div_comm]

theorem innerFrame (h : CappedRun S d n k) (i : ℕ) (hi : i ≤ k+1) :
    edgeA S d n i * edgeD S d n k i =
      (-1 : K) ^ (k*i) * edgeB S d n i * edgeC S d n k i := by
  rw [(geomTop h.1 h.2.1 i hi).2, (geomBottom h i hi).2, (geomLeft h i hi).2,
    (geomRight h i hi).2, mul_mul_mul_comm, ← mul_pow, ratioLaw h, mul_pow, mul_pow,
    pow_mul, show edgeA S d n 0 = edgeB S d n 0 by simp [edgeA, edgeB],
    show edgeD S d n k 0 = edgeC S d n k 0 by simp [edgeD, edgeC, ← add_assoc]]
  ring

end Plw
