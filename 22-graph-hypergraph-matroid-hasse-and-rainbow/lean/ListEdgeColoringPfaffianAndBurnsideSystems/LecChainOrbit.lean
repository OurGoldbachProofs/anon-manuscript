import Mathlib.SetTheory.Cardinal.Finite
import ListEdgeColoringPfaffianAndBurnsideSystems.LecChainFixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Chain

variable {V H : Type} [Fintype V] [DecidableEq V] [Group H] [Fintype H]
    {c : Rounds V} {r : H →* Equiv.Perm V}

theorem stable (r : H →* Equiv.Perm V) (g : H) (x : V) :
    r g x ∈ held r ↔ x ∈ held r := by
  constructor
  · intro h
    have hx := mem.mp h g
    exact (r g).injective hx ▸ h
  intro h
  rwa [mem.mp h g]

theorem choose_point (r : H →* Equiv.Perm V) {p : ℕ} [Fact p.Prime]
    (hlt : (held r).card < Fintype.card V) :
    let _ : MulAction H V := MulAction.compHom V r
    ∃ x ∉ held r, multiplicity p (Nat.card (MulAction.orbit H x)) ≤
      multiplicity p (Fintype.card V - (held r).card) := by
  classical
  let _ : MulAction H V := MulAction.compHom V r
  let w (x : V) : ℤ := if x ∉ held r then 1 else 0
  have hw (g : H) (x : V) : w (g • x) = w x := by
    change w (r g x) = w x
    simp only [w, stable]
  let n := Fintype.card V - (held r).card
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
  have ht : ∑ x, w x = n := by
    simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [show (Finset.univ.filter fun i => i ∉ held r) = Finset.univ \ held r by
      ext; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  dsimp only
  by_contra! h
  have hd : (p : ℤ) ^ (multiplicity p n + 1) ∣ (n : ℤ) := by
    rw [← ht, Burnside.sum_orbits H w hw]
    refine Finset.dvd_sum fun o _ => ?_
    by_cases ho : o.out ∈ held r
    · simp only [w, not_not.mpr ho, ite_false, mul_zero, dvd_zero]
    have : Nonempty (MulAction.orbit H o.out) := ⟨⟨_,MulAction.mem_orbit_self o.out⟩⟩
    apply dvd_mul_of_dvd_left
    rw [← Int.natCast_pow, Int.natCast_dvd_natCast,
      multiplicity_dvd_iff_le Fintype.card_pos.ne']
    simpa only [Nat.card_eq_fintype_card,n] using Nat.succ_le_of_lt (h _ ho)
  rw [← Int.natCast_pow, Int.natCast_dvd_natCast, multiplicity_dvd_iff_le hn] at hd
  omega

end Chain

end Lec
