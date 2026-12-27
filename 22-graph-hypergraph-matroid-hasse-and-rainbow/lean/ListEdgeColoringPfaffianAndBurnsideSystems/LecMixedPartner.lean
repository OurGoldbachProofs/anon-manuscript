import ListEdgeColoringPfaffianAndBurnsideSystems.LecLayers

import Mathlib.GroupTheory.Perm.Support

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers

variable {p : ℕ}

variable {a b t : F p} {c : Board p}

/-- The colour below is fixed under every allowed colour translation.
For p prime it differs from the dummy diagonal colour. -/
def partner (c : Board p) (i : V p) : V p := (row c i).symm (.inr 1)

theorem partner_edge (c : Board p) (i : V p) :
    row c i (partner c i) = .inr 1 :=
  (row c i).apply_symm_apply _

theorem partner_twice (c : Board p) (i : V p) : partner c (partner c i) = i := by
  apply (row c (partner c i)).injective
  rw [partner_edge, flip, partner_edge]

theorem partner_stable (h : Stable a b t c) (i : V p) :
    partner c (shift a b i) = shift a b (partner c i) := by
  apply (row c (shift a b i)).injective
  rw [partner_edge, h, partner_edge, shift_r, zero_add]

theorem partner_free [Fact p.Prime] (c : Board p) (i : V p) : partner c i ≠ i := by
  intro he
  have hc := partner_edge c i
  rw [he, diag] at hc
  exact zero_ne_one (Sum.inr.inj hc)

theorem mobile_even [Fact p.Prime] (h : Stable a b t c) :
    Even (shift a b).support.card := by
  have eq : ∑ _i ∈ (shift a b).support, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => partner c i) (fun _ _ => by decide)
      (fun i _ _ => partner_free c i) ?_ (fun i _ => partner_twice c i)
    intro i hi
    apply Equiv.Perm.mem_support.mpr
    intro he
    have ht := partner_stable h (partner c i)
    rw [he, partner_twice] at ht
    exact (Equiv.Perm.mem_support.mp hi) ht.symm
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at eq
  exact ZMod.natCast_eq_zero_iff_even.mp eq

theorem moving_left_size [NeZero p] (ha : a ≠ 0) : (shift a 0).support.card = p := by
  have eq : (shift a 0).support =
      Finset.univ.map (Function.Embedding.inl : F p ↪ V p) := by
    ext i
    cases i <;> simp [Equiv.Perm.mem_support, ha]
  rw [eq, Finset.card_map, Finset.card_univ, ZMod.card]

theorem moving_right_size [NeZero p] (hb : b ≠ 0) : (shift 0 b).support.card = p := by
  have eq : (shift 0 b).support =
      Finset.univ.map (Function.Embedding.inr : F p ↪ V p) := by
    ext i
    cases i <;> simp [Equiv.Perm.mem_support, hb]
  rw [eq, Finset.card_map, Finset.card_univ, ZMod.card]

theorem axes_excluded [Fact p.Prime] (hp : Odd p) (h : Stable a b t c) :
    a = 0 ↔ b = 0 := by
  have he := mobile_even h
  constructor
  · rintro rfl
    by_contra hb
    rw [moving_right_size hb] at he
    exact (Nat.not_even_iff_odd.mpr hp) he
  rintro rfl
  by_contra ha
  rw [moving_left_size ha] at he
  exact (Nat.not_even_iff_odd.mpr hp) he

end Lec.Layers
