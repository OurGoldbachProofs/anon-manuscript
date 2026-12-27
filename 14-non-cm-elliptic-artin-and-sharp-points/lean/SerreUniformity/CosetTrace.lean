import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.CosetTrace

/-- Sizes of a subgroup in GL₂(2), and the dimension of its linear span. -/
def binarySpan (t a : ℕ) : Prop :=
  (t = 1 ∧ a = 1) ∨ (t = 2 ∧ a = 2) ∨ (t = 3 ∧ a = 2) ∨ (t = 6 ∧ a = 4)

theorem evenEnvelope {t a : ℕ} (h : binarySpan t a) :
    2 * (t * 2^(4-a)) ≤ 24 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem cosetBound {G H T K : Type*} [Fintype G] [Fintype H] [Fintype T] [Fintype K]
    (f : G → Bool × H) (g : H → T × K)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {a : ℕ} (hs : binarySpan (Fintype.card T) a) (hk : Fintype.card K ≤ 2^(4-a)) :
    Fintype.card G ≤ 24 := by
  have h := Fintype.card_le_of_injective f hf
  have i := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_bool] at h
  rw [Fintype.card_prod] at i
  exact le_trans h (le_trans (Nat.mul_le_mul_left 2
    (le_trans i (Nat.mul_le_mul_left _ hk))) (evenEnvelope hs))

/-- Detect a nonzero trace on a whole congruence class. The argument
uses only the first nonvanishing binary digit of a normalized functional. -/
theorem leadingDigit {R : Type*} [CommRing R] {a b c d : R}
    (ha : ¬ 2*d ∣ a) (hb : b = a + 2*(d*c)) : b ≠ 0 := by
  intro hz
  apply ha
  refine ⟨-c, ?_⟩
  rw [eq_neg_of_add_eq_zero_left (show a + 2*(d*c) = 0 by rw [← hb, hz])]
  ring

theorem saturationWitness {R : Type*} [CommRing R] {d : R}
    [IsDomain R] (h : d ≠ 0) (hu : ¬ 2 ∣ (1 : R)) : ¬ 2*d ∣ d := by
  intro hd
  rcases hd with ⟨k,hk⟩
  apply hu
  refine ⟨k, ?_⟩
  exact mul_left_cancel₀ h (calc
    d*1 = d := mul_one _
    _ = 2*d*k := hk
    _ = d*(2*k) := by ring)

theorem oddSeparation {a b : ℤ} (ha : a % 2 = 1) (hab : a % 2 = b % 2) :
    b ≠ 0 := by omega

theorem doubleDivisor {p a : ℕ} (hp : p%2 = 1) (hd : p ∣ a)
    (ha : a%2 = 0) (h0 : 0 < a) : 2*p ≤ a := by
  rcases hd with ⟨k,rfl⟩
  have hk : k ≠ 0 := by intro he; simp [he] at h0
  have hk' : k ≠ 1 := by intro he; rw [he, mul_one] at ha; omega
  rw [mul_comm]
  exact Nat.mul_le_mul_left p (by omega)

inductive TraceParity
  | odd
  | even

def cap : TraceParity → ℕ
  | .odd => 12
  | .even => 24

theorem degreeBound {t a n : ℕ} (h : binarySpan t a)
    (kind : TraceParity)
    (hn : n ≤ match kind with
      | .odd => 2*6
      | .even => 2 * (t * 2^(4-a))) : n ≤ cap kind := by
  cases kind
  · exact hn
  · exact le_trans hn (evenEnvelope h)

end SerreUniformity.CosetTrace

#print axioms SerreUniformity.CosetTrace.evenEnvelope
#print axioms SerreUniformity.CosetTrace.cosetBound
#print axioms SerreUniformity.CosetTrace.leadingDigit
#print axioms SerreUniformity.CosetTrace.saturationWitness
#print axioms SerreUniformity.CosetTrace.oddSeparation
#print axioms SerreUniformity.CosetTrace.doubleDivisor
#print axioms SerreUniformity.CosetTrace.degreeBound
