import GraphMatroidCore.RainbowLatin
import Mathlib.Data.Nat.Factorization.Basic

namespace GraphMatroid
open AddAction AddSubgroup
variable {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G]
  {p k : ℕ}

theorem outsidePrime (X : Type*) [Finite X] [AddAction G X] (hp : p.Prime)
    (hd : p ^ k ∣ Nat.card G) :
    p ^ k ∣ Nat.card {x : X // ¬ torsion G p ≤ stabilizer G x} := by
  let Y := {x : X // ¬ torsion G p ≤ stabilizer G x}
  let act (a : G) (x : Y) : Y :=
    ⟨a +ᵥ x.1, fun bad => x.2 (fun t ht => by
      have e : t +ᵥ (a +ᵥ x.1) = a +ᵥ x.1 := bad ht
      rw [← add_vadd, add_comm, add_vadd] at e
      exact (AddAction.injective a) e)⟩
  let _ : AddAction G Y := {
    vadd := act
    zero_vadd := fun x => Subtype.ext (zero_vadd G x.val)
    add_vadd := fun a b x => Subtype.ext (add_vadd a b x.val) }
  apply countOrbits G Y
  intro y
  have hc : p.Coprime (Nat.card (stabilizer G y)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    apply y.property
    intro a ha
    have hh : a +ᵥ y = y := (torsionInside hp _ h).1 ha
    exact congrArg Subtype.val hh
  apply (hc.pow_left k).dvd_of_dvd_mul_right
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G y),
    ← card_eq_card_quotient_mul_card_addSubgroup]
  exact hd

theorem sizeQuotient {m : ℕ} (hp : p.Prime) (hk : p ^ k ∣ m)
    (hm : 1 < m) (h4 : m * p ≠ 4) : k + 1 < m := by
  have h := Nat.le_of_dvd (by omega : 0 < m) hk
  match k with
  | 0 => exact hm
  | 1 =>
    rw [pow_one] at h
    have h2 := hp.two_le
    by_contra! H
    obtain rfl : p = 2 := by omega
    obtain rfl : m = 2 := by omega
    exact h4 rfl
  | k+2 => exact (largeExponent hp (by omega : 2 ≤ k+2)).trans_le h

/-- Simultaneous directions on cyclic groups of composite order other than four. -/
theorem compositeSquare (S : Set (G →+ G)) (hn : ¬ (Nat.card G).Prime)
    (h4 : Nat.card G ≠ 4) :
    Nat.card G ^ 2 ∣ Nat.card {f // Rainbow S f} := by
  rw [normalCount, sq]
  apply Nat.mul_dvd_mul_left
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    have hpd : p ∣ Nat.card G := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hd
    have hT : Nat.card (torsion G p) = p := by
      apply (torsionInside hp (⊤ : AddSubgroup G) _).2
      rwa [Nat.card_congr AddSubgroup.topEquiv.toEquiv]
    have e : Nat.card G = Nat.card (Bucket G p) * p := by
      conv_rhs => rhs; rw [← hT]
      exact card_eq_card_quotient_mul_card_addSubgroup _
    have hq : 1 < Nat.card (Bucket G p) := by
      have hpos : 0 < Nat.card (Bucket G p) := Nat.card_pos
      by_contra! h
      rw [show Nat.card (Bucket G p) = 1 by omega, one_mul] at e
      exact hn (e.symm ▸ hp)
    have h' := hd
    rw [pow_succ, e] at h'
    have hk := sizeQuotient hp (Nat.dvd_of_mul_dvd_mul_right hp.pos h') hq
      (fun h => h4 (e.trans h))
    rw [splitCount (Normal S) (fun f => torsion G p ≤ stabilizer G f)]
    apply dvd_add
    · have h := phaseDivides S p
      rw [hT] at h
      exact (Nat.pow_dvd_pow p (by omega : k + 1 ≤ Nat.card (Bucket G p) - 1)).trans h
    · exact outsidePrime _ hp hd

end GraphMatroid
