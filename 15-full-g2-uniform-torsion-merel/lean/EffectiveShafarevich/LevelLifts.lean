import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.LevelLifts

/-! Level change and integral points of a fine moduli scheme. -/
variable {A L P V : Type*}

def FaltingsChai (good : A → V → Prop) (level : A → L → P → Prop)
    (extendsToInterior : P → V → Prop) (invertible : V → Prop) : Prop :=
  ∀ a l p v, level a l p → good a v → invertible v → extendsToInterior p v

def TorsionField (splits : A → L → Prop) (degree : L → ℕ)
    (unram : L → V → Prop) (good : A → V → Prop) (primeTo : V → Prop)
    (cyclotomic : L → Prop) (bound : ℕ) : Prop :=
  ∀ a l, splits a l → degree l ≤ bound ∧ cyclotomic l ∧
    ∀ v, good a v → primeTo v → unram l v

def FullLevel (splits : A → L → Prop) (level : A → L → P → Prop) : Prop :=
  ∀ a, ∃ l p, splits a l ∧ level a l p

def localOrder (g p excess : ℕ) : ℕ :=
  (p - 1) * p ^ (g*g) * (∏ i ∈ Finset.range g, (p^(2*(i+1)) - 1)) *
    p ^ (excess * (2*g*g+g+1))

theorem lift_integral
    {good : A → V → Prop} {level : A → L → P → Prop}
    {interior : P → V → Prop} {primeTo : V → Prop}
    {splits : A → L → Prop} {degree : L → ℕ}
    {unram : L → V → Prop} {cyc : L → Prop} {M : ℕ}
    (field : TorsionField splits degree unram good primeTo cyc M)
    (lift : FullLevel splits level) (model : FaltingsChai good level interior primeTo)
    {a : A} {S : Set V} (ha : ∀ v, v ∉ S → good a v) :
    ∃ l p, level a l p ∧ degree l ≤ M ∧ cyc l ∧
      ∀ v, v ∉ S ∪ {u | ¬ primeTo u} → unram l v ∧ interior p v := by
  obtain ⟨l,p,hs,hl⟩ := lift a
  obtain ⟨hd,hc,hu⟩ := field a l hs
  refine ⟨l,p,hl,hd,hc,?_⟩
  intro v hv
  have hg := ha v (fun h => hv (Or.inl h))
  have hi : primeTo v := Classical.byContradiction fun h => hv (Or.inr h)
  exact ⟨hu v hg hi, model a l p v hl hg hi⟩

/-- Absolute norm obstruction for a nontrivial root of unity congruent to one. -/
theorem norm_threshold {N d norm : ℕ} (level : 3 ≤ N) (degree : 0 < d)
    (nonzero : 0 < norm) (lower : N ^ d ∣ norm) (upper : norm ≤ 2 ^ d) : False := by
  exact (not_lt_of_ge ((Nat.le_of_dvd nonzero lower).trans upper))
    (Nat.pow_lt_pow_left (by omega) degree.ne')

theorem minus_one_test (N : ℕ) (h : 0 < N) : N ∣ 2 ↔ N = 1 ∨ N = 2 := by
  constructor
  · intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · rintro (rfl | rfl) <;> decide

theorem involution {R : Type*} [Ring R] [Nontrivial R] [CharZero R] :
    (-1 : R) * (-1) = 1 ∧ (-1 : R) ≠ 1 := by
  constructor
  · simp
  · intro h
    have hh : (2 : R) = 0 := by
      rw [show (2 : R) = 1 + 1 by norm_num]
      calc
        _ = -1 + (1 : R) := congrArg (fun x : R => x + 1) h.symm
        _ = 0 := neg_add_cancel _
    exact two_ne_zero hh

theorem small_orders :
    localOrder 1 3 0 = 48 ∧ localOrder 2 3 0 = 103680 ∧
    localOrder 1 2 1 = 96 ∧ localOrder 1 2 0 * localOrder 1 3 0 = 288 := by
  decide

theorem marked_line : (-2 : ℤ) + 1 < 0 ∧ 0 < (-2 : ℤ) + 3 ∧ (-2 : ℤ) < 0 := by
  decide

end EffectiveShafarevich.LevelLifts

#print axioms EffectiveShafarevich.LevelLifts.lift_integral
#print axioms EffectiveShafarevich.LevelLifts.norm_threshold
#print axioms EffectiveShafarevich.LevelLifts.minus_one_test
#print axioms EffectiveShafarevich.LevelLifts.involution
#print axioms EffectiveShafarevich.LevelLifts.small_orders
#print axioms EffectiveShafarevich.LevelLifts.marked_line
