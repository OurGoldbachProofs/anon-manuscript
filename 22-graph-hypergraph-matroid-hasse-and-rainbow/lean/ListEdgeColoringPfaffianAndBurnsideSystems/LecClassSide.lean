import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassEncode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ}

def side (b : Bool) (x : F p) : V p := if b then .inr x else .inl x

theorem side_inj (b : Bool) : Function.Injective (side (p := p) b) := by
  intro x y h
  cases b <;> simpa [side] using h

theorem side_shift (b : Bool) (a x : F p) :
    shift a a (side b x) = side b (a + x) := by
  cases b <;> rfl

variable (c : SymmetricBoard p)

theorem side_stable (b : Bool) (a x y : F p) :
    row c.val (side b (a + x)) (side b (a + y)) =
    shift a 0 (row c.val (side b x) (side b y)) := by
  rw [← side_shift, ← side_shift]
  exact c.property a _ _

theorem cross_stable (a x y : F p) :
    row c.val (.inl (a + x)) (.inr (a + y)) =
    shift a 0 (row c.val (.inl x) (.inr y)) :=
  c.property a (.inl x) (.inr y)

theorem side_neg (b : Bool) (x : F p) :
    row c.val (side b 0) (side b (-x)) =
    shift (-x) 0 (row c.val (side b 0) (side b x)) := by
  have h := side_stable c b (-x) x 0
  rw [neg_add_cancel, add_zero, flip c.val (side b x)] at h
  exact h

theorem cross_origin {d t : F p} (h : row c.val (.inl 0) (.inr d) = .inl t) :
    row c.val (.inr 0) (.inl (-d)) = .inl (-d + t) := by
  have hx := cross_stable c (-d) 0 d
  rw [h, add_zero, neg_add_cancel, shift_l, flip] at hx
  exact hx

variable [NeZero p]

theorem exists_moving : ∃ d t : F p, row c.val (.inl 0) (.inr d) = .inl t := by
  by_contra! hn
  have h (d : F p) : ∃ y, row c.val (.inl 0) (.inr d) = .inr y := by
    cases he : row c.val (.inl 0) (.inr d) with
    | inl t => exact (hn d t he).elim
    | inr y => exact ⟨y, rfl⟩
  choose j hj using h
  have inj : Function.Injective j := by
    intro x y he
    apply Sum.inr.inj (α := F p)
    apply (row c.val (.inl 0)).injective
    rw [hj, hj, he]
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj 0
  have hh := hj x
  rw [hx, ← diag c.val (.inl 0)] at hh
  exact Sum.inr_ne_inl ((row c.val (.inl 0)).injective hh)

omit [NeZero p] in
theorem no_opposite [Fact p.Prime] (hp : Odd p) {x : F p} (hx : -x = x) : x = 0 := by
  have hn : (2 : F p) ≠ 0 := by
    have hl : 2 < p := by
      have h := (Fact.out : p.Prime).two_le
      rw [Nat.odd_iff] at hp
      omega
    have hne : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hl
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hne
  apply (mul_eq_zero.mp _).resolve_left hn
  rw [two_mul]
  simpa only [hx] using neg_add_cancel x

omit [NeZero p] in
theorem inside_moving [Fact p.Prime] (hp : Odd p) (b : Bool) {x : F p} (hx : x ≠ 0) :
    ∃ y, row c.val (side b 0) (side b x) = .inl y := by
  cases he : row c.val (side b 0) (side b x) with
  | inl y => exact ⟨y, rfl⟩
  | inr y =>
    have h := side_neg c b x
    rw [he, shift_r, zero_add, ← he] at h
    exact (hx (no_opposite hp (side_inj b ((row c.val (side b 0)).injective h)))).elim

end Lec.Layers
