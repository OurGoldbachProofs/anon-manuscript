import ListEdgeColoringPfaffianAndBurnsideSystems.LecChainBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Chain

variable {p d n : ℕ} [Fact p.Prime] {L : ℕ → ℕ}

/-- Certificate for the signed mass. A whole relabeling orbit has the divisor,
including both positive and negative weights. -/
theorem signed_dvd (cert : Check d p L) (hf : p ^ (n+L 0) ∣ d.factorial) :
    (p : ℤ) ^ n ∣ Rounds.signed (Fin d) := by
  classical
  let G := Equiv.Perm (Fin d)
  let _ := Rounds.action (MonoidHom.id G)
  have hw : ∀ (g : G) (c : Rounds (Fin d)), Rounds.weight (g • c) = Rounds.weight c :=
    fun g c => Rounds.weight_rename g c
  rw [Rounds.signed, Burnside.sum_orbits G _ hw]
  refine Finset.dvd_sum fun o _ => dvd_mul_of_dvd_left ?_ _
  let x := o.out
  let H := MulAction.stabilizer G x
  have eq := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  have hc : Check (Fintype.card (Fin d)) p L := by rwa [Fintype.card_fin]
  have bound := stabilizer_bound (c := x) hc H.subtype_injective (fun g => g.property)
  have ub := bound.trans (hc.mono (Nat.zero_le _) (Finset.card_le_univ _))
  have : Nonempty (MulAction.orbit G x) := ⟨⟨_,MulAction.mem_orbit_self x⟩⟩
  have h : p ^ (n+L 0) ∣ Fintype.card G := by
    unfold G
    rwa [Fintype.card_perm,Fintype.card_fin]
  rw [multiplicity_dvd_iff_le Fintype.card_pos.ne', ← eq,
    Nat.multiplicity_mul Fintype.card_pos.ne' Fintype.card_pos.ne'] at h
  change (p : ℤ) ^ n ∣ (Fintype.card (MulAction.orbit G x) : ℤ)
  rw [← Int.natCast_pow, Int.natCast_dvd_natCast, multiplicity_dvd_iff_le Fintype.card_pos.ne']
  change multiplicity p (Fintype.card (MulAction.stabilizer G x)) ≤ L 0 at ub
  omega

end Chain

end Lec
