import Mathlib.Tactic.LinearCombination
import GraphMatroidExtCore.LatticeCompression
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GraphMatroidExt
open MulAction Finset
variable {A : Type*} [AddCommGroup A]

def periodPair (f : A → A) (x y : A) := ∀ z, f (z + x) = f z + y

theorem periodDifference {f : A → A} {x y a b : A}
    (h : periodPair f x y) (k : periodPair f a b) : periodPair f (x-a) (y-b) := by
  intro z
  have e := k (z+(x-a))
  rw [add_assoc, sub_add_cancel, h] at e
  rw [show f z + (y-b) = f z + y - b by abel, e,add_sub_cancel_right]

theorem rankOneRigidity {f : A → A} (D : AddSubgroup A) (T : A →+ A) (u v : A)
    (small : ∀ x, T x - x ∈ D)
    (avoid : ∀ x y, periodPair f x y → x ∈ D → y ∈ D → x = 0 ∧ y = 0)
    (eq : ∀ x, f (T x + u) = T (f x) + v) (x y : A) (h : periodPair f x y)
    (sur : Function.Surjective T) : T x = x ∧ T y = y := by
  have h' : periodPair f (T x) (T y) := by
    intro z
    obtain ⟨w,hw⟩ := sur (z-u)
    rw [← sub_add_cancel z u, ← hw, add_right_comm (T w), ← map_add, eq, eq, h, map_add]
    abel
  obtain ⟨a,b⟩ := avoid _ _ (periodDifference h' h) (small _) (small _)
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b⟩

theorem sameShear {f : A → A} {T : A →+ A} (sur : Function.Surjective T)
    {a b u v : A} (h : ∀ x, f (T x + a) = T (f x) + u)
    (k : ∀ x, f (T x + b) = T (f x) + v) : periodPair f (a-b) (u-v) := by
  intro z
  obtain ⟨w,hw⟩ := sur (z-b)
  rw [← sub_add_cancel z b, ← hw, add_assoc, add_sub_cancel, h, k]
  abel

theorem orbitBound {p k : ℕ} (hp : p.Prime)
    {U X : Type*} [Group U] [Finite U] [Finite X] [MulAction U X]
    (hu : Nat.card U = p ^ (k+k+1))
    (hs : ∀ x : X, Nat.card (stabilizer U x) ≤ p ^ k) :
    p ^ (k+1) ∣ Nat.card X := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient U X)
  rw [Nat.card_congr (selfEquivSigmaOrbits U X), Nat.card_sigma]
  apply dvd_sum
  intro i _
  let x := Quotient.out i
  have hx := (stabilizer U x).card_eq_card_quotient_mul_card_subgroup
  rw [hu] at hx
  rw [Nat.card_congr (orbitEquivQuotientStabilizer U x)]
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp
    (show Nat.card (stabilizer U x) ∣ p ^ (k+k+1) by rw [hx]; exact dvd_mul_left _ _)
  have hl := hs x
  rw [hj] at hl
  have hjk := (Nat.pow_le_pow_iff_right hp.one_lt).mp hl
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < Nat.card (stabilizer U x) from Nat.card_pos)
  rw [← hx,hj, ← pow_add]
  exact pow_dvd_pow _ (by omega)

def tri (d : ℕ) := d * (d-1) / 2

theorem flagValuation (i j : ℕ) : tri (i+j) = tri i + tri j + i*j := by
  have he (d : ℕ) : 2 * tri d + d = d*d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      unfold tri at *
      rw [Nat.add_sub_cancel, add_mul, one_mul]
      cases d with
      | zero => decide
      | succ n =>
        rw [Nat.add_sub_cancel] at ih
        have ha : (n+1+1)*(n+1+1) = (n+1)*(n+1) + (n+1) + (n+1) + 1 := by ring
        have hb : (n+1)*(n+1) = (n+1)*n + (n+1) := by ring
        omega
  nlinarith only [he (i+j),he i,he j]

/-- The weighted flag recurrence preserves the triangular valuation. -/
theorem weightedRecursion {p : ℕ} (a w : ℕ → ℤ) (g : ℕ → ℕ → ℤ)
    (ha : ∀ n, (p : ℤ) ^ tri n ∣ a n)
    (hw : ∀ n, w n = - ∑ i ∈ range n, g n i * (p : ℤ) ^ (i*(n-i)) * w i * a (n-i) ∨ n = 0)
    (n : ℕ) : (p : ℤ) ^ tri n ∣ w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases hw n with h | rfl
    · rw [h, dvd_neg]
      apply dvd_sum
      intro i hi
      have lt := mem_range.mp hi
      have ht := flagValuation i (n-i)
      rw [Nat.add_sub_of_le lt.le] at ht
      rw [ht,pow_add,pow_add]
      obtain ⟨u,hu⟩ := ih i lt
      obtain ⟨v,hv⟩ := ha (n-i)
      rw [hu,hv]
      exact ⟨g n i * u * v, by ring⟩
    · simp [tri]

theorem rankTwoResidue (p s : ℤ)
    (a₂ : ℤ) (ha : a₂ = p^4 - s*(p+1)*p^2 + s*p + (s*(s-1)/2)*(p+1)*p)
    (w₂ : ℤ) (hw : w₂ = -a₂ + p*(p+1)*(p-s)^2) :
    p^2 ∣ w₂ - p*(s*(s-1)/2) := by
  have he : 2*(s*(s-1)/2) = s*(s-1) := by
    rcases Int.even_or_odd s with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [show (k+k)*(k+k-1) = 2*(k*(k+k-1)) by ring, Int.mul_ediv_cancel_left _ (by decide)]
    · rw [show (2*k+1)*(2*k+1-1) = 2*((2*k+1)*k) by ring,Int.mul_ediv_cancel_left _ (by decide)]
  rw [hw,ha]
  refine ⟨-p^2+s*(p+1)-s*(s-1)/2+(p+1)*(p-2*s)+s^2, ?_⟩
  linear_combination -p * he

end GraphMatroidExt
