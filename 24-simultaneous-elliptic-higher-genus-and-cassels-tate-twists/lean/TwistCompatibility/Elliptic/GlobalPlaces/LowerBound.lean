import TwistCompatibility.Elliptic.GlobalPlaces.LowerCount

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Chain
open TwistCompatibility.Upstream.Graph (Data)

theorem power_gap (x n : ℕ) (hx : 0 < x) :
    x^(n+1) ≤ (x-1)^(n+1) + (n+1)*x^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have hu : (x-1)^(n+1) ≤ x^(n+1) := Nat.pow_le_pow_left (Nat.sub_le x _) _
    have ht : (x-1)^(n+1) * x = (x-1)^(n+1+1) + (x-1)^(n+1) := by
      rw [pow_succ]
      have he := Nat.sub_add_cancel hx
      conv_lhs => rhs; rw [← he]
      ring
    calc
      x^(n+1+1) = x^(n+1) * x := pow_succ _ _
      _ ≤ ((x-1)^(n+1) + (n+1)*x^n)*x := Nat.mul_le_mul_right _ ih
      _ = (x-1)^(n+1+1) + (x-1)^(n+1) + (n+1)*x^(n+1) := by
        rw [add_mul,ht,mul_assoc,← pow_succ]
      _ ≤ (x-1)^(n+1+1) + (n+1+1)*x^(n+1) := by rw [add_mul (n+1),one_mul]; omega

theorem large_field (m C q : ℕ) (hc : C < 2^m) (hq : m*2^m < q) :
    C*q^m < (2*q-1)^m := by
  cases m with
  | zero => simpa using hc
  | succ n =>
    have h' : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
    have h : (n+1)*2^n < q := by rw [pow_succ] at hq; nlinarith
    have ha := Nat.mul_lt_mul_of_pos_right h (pow_pos h' n)
    rw [mul_assoc,mul_comm q,← pow_succ,← mul_pow] at ha
    have hb := Nat.mul_le_mul_right (q^(n+1)) (show C+1 ≤ 2^(n+1) from hc)
    rw [add_mul,one_mul,← mul_pow] at hb
    have hgap := power_gap (2*q) n (by omega)
    omega

def Uniform (b C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] {k a : ℕ} (P : Ports K a)
    (D : Data K k) (f : Fin k → K) (S : Finset (Fin k)),
    S.card = b → Ports.Normal D → (∀ i, D.e i = 0 ∨ D.e i = 1) →
    ∀ p : Fin a → K, Nat.card {v // P.Locus D f S p v} ≤
      C * Fintype.card K ^ (S.card - (tests D f S).rank)

theorem specialize {m C : ℕ} (h : Uniform (m+1) C) (K : Type)
    [Field K] [CharP K 2] [Fintype K] :
    (2*Fintype.card K-1)^m ≤ C * Fintype.card K^m := by
  have hh := h K (ports K) (data K m) 0 Finset.univ (by simp)
    (normal K m) (fun _ => Or.inr rfl) 0
  rwa [exact_count,rank_one,Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] at hh

/-- A field-independent integer coefficient for precisely the support
locus in formula (9) must be at least two to the power b minus one. -/
theorem necessary {m C : ℕ} (h : Uniform (m+1) C) : 2^m ≤ C := by
  let n := m*2^m+1
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  have hq : m*2^m < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 n (Nat.succ_ne_zero _)]
    exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  exact le_of_not_gt fun hc => (large_field _ _ _ hc hq).not_ge (specialize h K)

theorem at_thirty_two {m C : ℕ} (h : Uniform (m+1) C) : 63^m ≤ C*32^m := by
  let K := GaloisField 2 5
  let : Fintype K := Fintype.ofFinite K
  have he := specialize h K
  rw [← Nat.card_eq_fintype_card,GaloisField.card 2 5 (by decide)] at he
  exact he

theorem small_lower (C : ℕ) :
    (Uniform 2 C → 2 ≤ C) ∧ (Uniform 3 C → 4 ≤ C) ∧ (Uniform 4 C → 8 ≤ C) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := at_thirty_two (m := 1) h
    omega
  · have := at_thirty_two (m := 2) h
    omega
  have := at_thirty_two (m := 3) h
  omega

end TwistCompatibility.Elliptic.Boundary.EqNine.Chain
