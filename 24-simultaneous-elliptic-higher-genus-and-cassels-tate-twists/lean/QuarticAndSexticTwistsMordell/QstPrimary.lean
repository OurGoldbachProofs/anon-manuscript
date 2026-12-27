module
public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

variable {p r τ s t : ℕ} {G : Type} [AddCommGroup G]

theorem pairing_skew (c : CasselsTate p G) (x y : killed p G) :
    c.pairing x y = - c.pairing y x := by
  have h := c.alternating (x + y)
  rw [map_add, AddMonoidHom.add_apply, AddSubgroup.coe_add, map_add, map_add,
    c.alternating, c.alternating, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem cycles_injective (C : Comparison p r τ s t G) : Function.Injective C.cycles := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply C.minor v
  intro w
  rw [hv, AddSubgroup.coe_zero, map_zero]

theorem primary_exponent (c : CasselsTate p G)
    (nd : ∀ v : killed p G, (∀ w, c.pairing w v = 0) → v = 0) (x : G) : p • x = 0 := by
  obtain ⟨n, hn⟩ := c.primary x
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_smul] at hn
    rw [hn, smul_zero]
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    let v : killed p G := ⟨p • x, ih _ hn⟩
    have h : v = 0 := by
      apply nd
      intro w
      change c.pairing w (p • x) = 0
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact congrArg (fun z : killed p G => (z : G)) h

theorem primary_iso (C : Comparison p r τ s t G) (surj : Function.Surjective C.cycles) :
    Nonempty (G ≃+ (Fin (2*t) → ZMod p)) := by
  have h : ∀ v : killed p G, (∀ w, C.ct.pairing w v = 0) → v = 0 := by
    intro v hv
    obtain ⟨u, rfl⟩ := surj v
    rw [C.minor u (fun w => hv (C.cycles w)), map_zero]
  have all : Function.Bijective (killed p G).subtype :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, primary_exponent C.ct h x⟩, rfl⟩⟩
  exact ⟨(AddEquiv.ofBijective (killed p G).subtype all).symm.trans
    (AddEquiv.ofBijective C.cycles ⟨cycles_injective C, surj⟩).symm⟩

theorem lift_primary (C : Comparison p r τ s t G) (hp : 1 < p)
    {b : ℕ} (lo : b ≤ r) (hi : s ≤ 2*t + (b + τ)) :
    r = b ∧ s = 2*t + (b + τ) ∧ Nonempty (G ≃+ (Fin (2*t) → ZMod p)) := by
  have hp0 : 0 < p := by omega
  have hc : Nat.card (killed p G) ≠ 0 := by
    intro h
    have hx := C.kummer
    rw [h, zero_mul] at hx
    exact (pow_ne_zero s hp0.ne') hx.symm
  let := Nat.finite_of_card_ne_zero hc
  have hk : Nat.card (Fin (2*t) → ZMod p) = p ^ (2*t) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have le := Nat.card_le_card_of_injective C.cycles (cycles_injective C)
  rw [hk] at le
  have hr : 2*t + (r + τ) ≤ s := by
    apply (Nat.pow_le_pow_iff_right hp).mp
    rw [pow_add, ← C.kummer]
    exact Nat.mul_le_mul_right _ le
  have rb : r = b := by omega
  have sb : s = 2*t + (r + τ) := by omega
  refine ⟨rb, by omega, primary_iso C ?_⟩
  apply Function.Bijective.surjective
  rw [Nat.bijective_iff_injective_and_card, hk]
  refine ⟨cycles_injective C, Nat.eq_of_mul_eq_mul_right (pow_pos hp0 (r + τ)) ?_⟩
  rw [← pow_add, C.kummer, sb]

theorem lift_two (C : Comparison 2 r 1 s t G) {b : ℕ}
    (lo : b ≤ r) (hi : s ≤ 2*t + b + 1) :
    r = b ∧ Nonempty (G ≃+ (Fin (2*t) → ZMod 2)) := by
  obtain ⟨e, _, h⟩ := lift_primary C (by decide) lo (by omega)
  exact ⟨e, h⟩

theorem lift_three (C : Comparison 3 r τ s t G) {b : ℕ}
    (lo : b ≤ r) (hi : s ≤ 2*t + b + τ) :
    r = b ∧ Nonempty (G ≃+ (Fin (2*t) → ZMod 3)) := by
  obtain ⟨e, _, h⟩ := lift_primary C (by decide) lo (by omega)
  exact ⟨e, h⟩

def altBlock (p : ℕ) (a : ZMod p) (x y : ZMod p × ZMod p) : ZMod p :=
  a * (x.1 * y.2 - x.2 * y.1)

theorem same_dimension_different_radical (p : ℕ) (hp : 1 < p) :
    (∀ a x, altBlock p a x x = 0) ∧
    (∀ x, (∀ y, altBlock p 1 x y = 0) → x = 0) ∧
    (∃ x ≠ 0, ∀ y, altBlock p 0 x y = 0) := by
  let : Fact (1 < p) := ⟨hp⟩
  refine ⟨fun a x => by simp [altBlock, mul_comm x.1], ?_, ⟨(1, 0), by simp, by simp [altBlock]⟩⟩
  rintro ⟨a,b⟩ h
  have f := h (0,1)
  have g := h (1,0)
  simp [altBlock] at f g
  simp [f,g]

theorem dimension_cannot_exclude_four :
    Nat.card (killed 2 (ZMod 2 × ZMod 2)) = Nat.card (killed 2 (ZMod 4 × ZMod 4)) ∧
    (∀ x : ZMod 2 × ZMod 2, 2 • x = 0) ∧
    (∃ x : ZMod 4 × ZMod 4, 4 • x = 0 ∧ 2 • x ≠ 0) := by
  have h (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] :
      Nat.card (killed 2 A) = Fintype.card {x : A // 2 • x = 0} :=
    Nat.card_eq_fintype_card (α := {x : A // 2 • x = 0})
  rw [h, h]
  decide +kernel

end QuarticAndSexticTwistsMordell
