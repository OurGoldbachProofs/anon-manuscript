import ListEdgeColoringPfaffianAndBurnsideSystems.LecChainOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Chain

variable {V H : Type} [Fintype V] [DecidableEq V] [Group H] [Fintype H]
    {c : Rounds V} {r : H →* Equiv.Perm V} {p d : ℕ} [Fact p.Prime]

def Check (d p : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ i : Fin (d+1), L (i.val+1) ≤ L i.val ∧
    (2*i.val < d → i.val = 0 ∨ i.val % 2 = 1 →
      L (2*i.val+1) ≤ L i.val ∧
      (d-i.val) % (p ^ (L i.val+1-L (2*i.val+1))) ≠ 0)

instance (d p : ℕ) (L : ℕ → ℕ) : Decidable (Check d p L) := by
  unfold Check
  infer_instance

variable {L : ℕ → ℕ}

omit [Fact p.Prime] in
theorem Check.mono (cert : Check d p L) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ d) :
    L b ≤ L a := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact le_trans (cert ⟨b,by omega⟩).1 (ih (by omega))

theorem Check.step (cert : Check d p L) {a b : ℕ}
    (h : 2*a+1 ≤ b) (hb : b ≤ d) (ha : a = 0 ∨ a % 2 = 1) :
    multiplicity p (d-a) + L b ≤ L a := by
  have ht := cert.mono h hb
  have he := (cert ⟨a,by omega⟩).2 (by dsimp; omega) ha
  dsimp only at he
  have hn := he.2
  rw [Ne, ← Nat.dvd_iff_mod_eq_zero, multiplicity_dvd_iff_le (by omega : d-a ≠ 0)] at hn
  omega

theorem stabilizer_bound {H : Type} [Group H] [Fintype H] {r : H →* Equiv.Perm V} (cert : Check (Fintype.card V) p L)
    (hi : Function.Injective r) (hc : ∀ g, Rounds.rename (r g) c = c) :
    multiplicity p (Fintype.card H) ≤ L (held r).card := by
  classical
  by_cases h : (held r).card = Fintype.card V
  · have hall := Finset.eq_univ_of_card _ h
    have hone : Fintype.card H = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨1, fun g => hi ?_⟩
      rw [map_one]
      exact Equiv.ext fun x => mem.mp (show x ∈ held r by rw [hall]; simp) g
    rw [hone,multiplicity_eq_zero_of_not_dvd (Fact.out : p.Prime).not_dvd_one]
    exact Nat.zero_le _
  have hlt := lt_of_le_of_ne (Finset.card_le_univ _) h
  let _ : MulAction H V := MulAction.compHom V r
  obtain ⟨x,hx,hval⟩ := choose_point (p := p) r hlt
  let K := MulAction.stabilizer H x
  let s := r.comp K.subtype
  have hgrow := grow hc hx s (fun k => ⟨k.val,rfl⟩) (fun k => k.property)
  have hb := cert.step hgrow (Finset.card_le_univ _) (parity hc)
  have ih := stabilizer_bound (r := s) cert
    (hi.comp K.subtype_injective) (fun k => hc k.val)
  have : Nonempty (MulAction.orbit H x) := ⟨⟨_,MulAction.mem_orbit_self x⟩⟩
  rw [Nat.card_eq_fintype_card] at hval
  rw [← MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x,
    Nat.multiplicity_mul Fintype.card_pos.ne' Fintype.card_pos.ne']
  exact le_trans (Nat.add_le_add hval ih) hb
termination_by Fintype.card V - (held r).card
decreasing_by
  change Fintype.card V - (held s).card < Fintype.card V - (held r).card
  omega

end Chain

end Lec
