import ListEdgeColoringPfaffianAndBurnsideSystems.LecActions
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.TypeTags.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Rounds

def translation (A : Type) [AddGroup A] : Multiplicative A →* Equiv.Perm A where
  toFun g := Equiv.addLeft g.toAdd
  map_one' := by ext i; exact zero_add i
  map_mul' g k := by ext i; exact add_assoc g.toAdd k.toAdd i

variable {V : Type} [Fintype V] [DecidableEq V]

theorem odd_dvd {q : ℕ} (hq : Odd q) (lt : q < Fintype.card V) :
    (q : ℤ) ∣ signed V := by
  have : NeZero q := ⟨by obtain ⟨k, hk⟩ := hq; omega⟩
  let W := Fin (Fintype.card V - q)
  have : Nonempty W := ⟨⟨0, by omega⟩⟩
  let e : V ≃ ZMod q ⊕ W := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, ZMod.card, W, Fintype.card_fin]; omega)
  rw [signed_congr e]
  have aux := odd_block (W := W) (translation (ZMod q)) (by rwa [ZMod.card])
    (by
      intro g hg i h
      apply hg
      apply Multiplicative.toAdd.injective
      exact add_right_cancel (h.trans (zero_add i).symm : g.toAdd + i = 0 + i))
  rwa [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod q) ≃ ZMod q),
    ZMod.card] at aux

theorem small_factorial {a : ℕ} (ha : 2 * a ≤ Fintype.card V) :
    (a.factorial : ℤ) ∣ signed V := by
  let W := Fin (Fintype.card V - a)
  let e : V ≃ Fin a ⊕ W := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, W, Fintype.card_fin]; omega)
  have eq : Fintype.card (Equiv.Perm (Fin a)) = a.factorial := by simp [Fintype.card_perm]
  rw [signed_congr e, ← eq]
  apply action_dvd (leftPart (Fin a) W)
  intro g c hc
  apply Equiv.ext
  intro i
  by_contra hn
  have hx : leftPart (Fin a) W g (.inl i) ≠ .inl i :=
    fun he => hn (Sum.inl.inj he)
  have hh := few_fixed hc hx
  rw [← Fintype.card_congr e, left_support] at hh
  have le := Finset.card_le_univ g.support
  rw [Fintype.card_fin] at le
  omega

end Rounds

end Lec
