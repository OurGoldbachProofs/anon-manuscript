import ListEdgeColoringPfaffianAndBurnsideSystems.LecDevelop

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Cyclic

variable {p : ℕ} [Fact p.Prime]

noncomputable def total (p : ℕ) [NeZero p] : ℤ := ∑ f : Layers.Starter p, Layers.sgn f

theorem weights (f : Layers.Starter p) :
    (Rounds.weight (develop f) : ZMod p) = Layers.sgn f := by
  have h (i : ZMod p) : (Equiv.Perm.sign ((develop f).row i) : ℤ) = Layers.sgn f :=
    congrArg Units.val (Equiv.Perm.sign_permCongr (Equiv.addLeft i) f.val)
  simp only [Rounds.weight, h, Finset.prod_const, Finset.card_univ, ZMod.card,
    Int.cast_pow, ZMod.pow_card]

theorem residue (p : ℕ) [Fact p.Prime] :
    (Rounds.signed (ZMod p) : ZMod p) = (total p : ZMod p) := by
  classical
  let _ := Rounds.action (Rounds.translation (ZMod p))
  have card : Fintype.card (Multiplicative (ZMod p)) = p :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
  have hw (g : Multiplicative (ZMod p)) (x : Rounds (ZMod p)) :
      Rounds.weight (g • x) = Rounds.weight x :=
    Rounds.weight_rename (Equiv.addLeft g.toAdd) x
  have fix (g : Multiplicative (ZMod p)) (hg : g ≠ 1) (x : Rounds (ZMod p)) :
      g • x = x ↔ Invariant x :=
    single (g := g.toAdd) (fun h => hg (Multiplicative.toAdd.injective h))
  rw [Rounds.signed, total, Int.cast_sum, Int.cast_sum, Burnside.cyclic card _ hw Invariant fix]
  exact (Fintype.sum_equiv (fold p) _ _ fun f => (weights f).symm).symm

end Cyclic

end Lec
