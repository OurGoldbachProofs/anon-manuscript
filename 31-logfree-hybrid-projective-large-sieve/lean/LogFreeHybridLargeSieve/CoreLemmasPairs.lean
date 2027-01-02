import LogFreeHybridLargeSieve.CoreLemmasWitness
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

theorem pairs (q j i : ℕ) (hq : 5 ≤ q) (hi : i < 2^j) :
    let a := 2*(2^j-1-i)
    let b := 2*i
    let d := 2*2^j
    let m := U q (a+1)
    let n := U q (b+1)
    let N := U q (d-1)
    Nat.Coprime m n ∧ Nat.Coprime (m*n) (U q d) ∧
      N < 2*(m*n) ∧ m*n ≤ N ∧ N*n = U q d * U q b + m := by
  intro a b d m n N
  have ha : Nat.Coprime (a+1) d := by
    unfold d
    rw [← pow_succ']
    exact (Nat.coprime_two_right.mpr ⟨2^j-1-i,rfl⟩).pow_right _
  have hb : Nat.Coprime (b+1) d := by
    unfold d
    rw [← pow_succ']
    exact (Nat.coprime_two_right.mpr ⟨i,rfl⟩).pow_right _
  have e : d = a+1+(b+1) := by unfold d a b; omega
  have hab := ha
  rw [e, Nat.coprime_self_add_right] at hab
  have lift (s t : ℕ) (h : Nat.Coprime s t) : Nat.Coprime (U q s) (U q t) := by
    unfold Nat.Coprime at *
    rw [strongGcd, h, U]
  refine ⟨lift _ _ hab, (lift _ _ ha).mul_left (lift _ _ hb), ?_⟩
  have ht : d-1 = a+b+1 := by omega
  have h := band q a b
  have hp := (growth q (d-2) (by omega)).1
  rw [show d-2+1 = a+b+1 by omega] at hp
  unfold N m n
  rw [ht]
  refine ⟨?_, h.1, ?_⟩
  · have hq' : 1 < q^2 := by nlinarith
    have hx := Nat.mul_lt_mul_of_pos_right (show q^2+1 < 2*q^2 by omega)
      (Nat.mul_pos (growth q a (by omega)).1 (growth q b (by omega)).1)
    exact lt_of_mul_lt_mul_left (by nlinarith [h.2] :
      q^2*U q (a+b+1) < q^2*(2*(U q (a+1)*U q (b+1)))) (Nat.zero_le _)
  rw [show d = a+b+2 by omega]
  exact reflectOdd q a i

theorem distinct (q : ℕ) (hq : 5 ≤ q) :
    StrictMono (fun i : ℕ => U q (2*i+1)) := by
  have h : StrictMono (U q) := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => simp [U]
    | succ i =>
      have hp := (growth q i (by omega)).1
      rw [U.eq_3]
      nlinarith
  exact fun _ _ he => h (by omega)
end LogFreeHybridLargeSieve
