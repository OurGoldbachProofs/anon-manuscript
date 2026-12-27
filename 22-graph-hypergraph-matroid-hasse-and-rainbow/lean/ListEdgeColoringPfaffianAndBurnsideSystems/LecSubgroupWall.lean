import ListEdgeColoringPfaffianAndBurnsideSystems.LecFamilyCoefficient
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Family

variable {d p : ℕ} (H : Subgroup (Equiv.Perm (Fin (d+1))))

theorem below_degree (hd : Odd d) (hmin : 5 ≤ d) (hp : p.Prime)
    (h : p ∣ Nat.card H) : p ≤ d := by
  have hb := dvd_trans h H.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,hp.dvd_factorial] at hb
  rcases hp.eq_two_or_odd with he|he
  · omega
  rw [Nat.odd_iff] at hd
  omega

/-- Includes every subgroup of vertex permutations whose order is divisible
by the chosen prime, whether transitive or intransitive. -/
theorem unordered_block (hd : Odd d) (hmin : 5 ≤ d) (hc : ¬ d.Prime)
    (hp : p.Prime) (h : p ∣ Nat.card H) :
    (p : ℤ) ∣ Rounds.signed (Fin d) := by
  have hb := below_degree H hd hmin hp h
  rcases hp.eq_two_or_odd with rfl|ho
  · exact Rounds.small_factorial (a := 2) (by rw [Fintype.card_fin]; omega)
  have he : p ≠ d := fun he => hc (he ▸ hp)
  exact Rounds.odd_dvd (Nat.odd_iff.mpr ho) (by rw [Fintype.card_fin]; omega)

theorem ordered_block {B : Type} [Fintype B] (J : B × Bool ≃ Option (Fin d))
    (hd : Odd d) (hmin : 5 ≤ d) (hp : p.Prime) (h : p ∣ Nat.card H) :
    (p : ℤ) ∣ (Sign.pfaffian J ℤ (Complete.flags d) ^ d).coeff
      (Sign.squarefree (Complete.Edge d)) := by
  rw [Sign.pfaffian_count]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
    (hp.dvd_factorial.mpr (below_degree H hd hmin hp h))) _

/-- Even the aggregate of the nonidentity fixed traces is zero mod p.
This concerns the first residue only, before division by any powers of p. -/
theorem nonidentity_block [Fintype H] [MulAction H (Rounds (Fin d))]
    [DecidableEq (Rounds (Fin d))] (hw : ∀ (g : H) (x : Rounds (Fin d)), Rounds.weight (g • x) = Rounds.weight x)
    (hd : Odd d) (hmin : 5 ≤ d) (hc : ¬ d.Prime) (hp : p.Prime) (h : p ∣ Nat.card H) :
    (p : ℤ) ∣ ∑ g ∈ (Finset.univ : Finset H).erase 1, Burnside.trace (Rounds.weight (V := Fin d)) g := by
  have ha := Burnside.trace_dvd Rounds.weight hw
  have he : Burnside.trace (Rounds.weight (V := Fin d)) (1 : H) = Rounds.signed (Fin d) := by
    simp [Burnside.trace,Rounds.signed]
  have hb := unordered_block H hd hmin hc hp h
  rw [Nat.card_eq_fintype_card] at h
  have hi := dvd_trans (Int.natCast_dvd_natCast.mpr h) ha
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : H)),he] at hi
  exact (dvd_add_left hb).mp hi

end Family

end Lec
