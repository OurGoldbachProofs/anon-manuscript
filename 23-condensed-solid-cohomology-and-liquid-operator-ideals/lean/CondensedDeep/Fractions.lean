import CondensedDeep.Relations

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {w : ℕ → ℕ}

def place (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => w n * place w n

lemma place_pos (hw : ∀ i, 2 ≤ w i) (n : ℕ) : 0 < place w n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (lt_of_lt_of_le (by decide) (hw n)) ih

/-- Send a finite functional to its mixed radix fraction. -/
def fraction (w : ℕ → ℕ) : Terms ℤ →+ ℚ :=
  Finsupp.liftAddHom (fun i => zmultiplesHom ℚ (1 / place w i))

lemma fraction_single (w : ℕ → ℕ) (n : ℕ) (a : ℤ) :
    fraction w (Finsupp.single n a) = (a : ℚ) / place w n := by
  rw [fraction, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, zsmul_eq_mul,
    ← mul_div_assoc, mul_one]

lemma fraction_move (hw : ∀ i, 2 ≤ w i) (i : ℕ) (a : ℤ) :
    fraction w (Finsupp.single i a) = fraction w (Finsupp.single (i+1) (w i • a)) := by
  have hi : (w i : ℚ) ≠ 0 := by exact_mod_cast (show w i ≠ 0 by have := hw i; omega)
  rw [fraction_single, fraction_single, place, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul, mul_div_mul_left _ _ hi]

lemma fraction_annihilates (hw : ∀ i, 2 ≤ w i) (x : Terms ℤ) :
    fraction w (act (tower w) ℤ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single i a => rw [act_tower_single, map_sub, ← fraction_move hw, sub_self]

lemma classes_move {A : Type} [AddCommGroup A] (hw : ∀ i, 2 ≤ w i) (i : ℕ) (a : A) :
    classes (tower_mono hw) A (Finsupp.single i a) =
      classes (tower_mono hw) A (Finsupp.single (i+1) (w i • a)) := by
  apply sub_eq_zero.mp
  rw [← map_sub, classes_exact]
  exact ⟨_,act_tower_single _ _ _⟩

lemma circle_kernel (hw : ∀ i, 2 ≤ w i) (x : Terms ℤ) :
    classes (tower_mono hw) ℤ x = 0 ↔ fraction w x = 0 := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := (classes_exact _ _).mp h
    exact fraction_annihilates hw y
  · intro h
    let b := (fraction w).prod (classes (tower_mono hw) ℤ)
    have hb (i : ℕ) (a : ℤ) : b (Finsupp.single i a) = b (Finsupp.single (i+1) (w i • a)) :=
      Prod.ext (fraction_move hw i a) (classes_move hw i a)
    obtain ⟨i,a,he⟩ := normal w b hb x
    have hv : fraction w (Finsupp.single i a) = 0 := (congrArg Prod.fst he.symm).trans h
    rw [fraction_single, div_eq_zero_iff] at hv
    have ha : a = 0 := by
      rcases hv with h₁|h₂
      · exact_mod_cast h₁
      · exact False.elim ((place_pos hw i).ne' (by exact_mod_cast h₂))
    have hc : classes (tower_mono hw) ℤ x = classes (tower_mono hw) ℤ (Finsupp.single i a) :=
      congrArg Prod.snd he
    rw [hc, ha, Finsupp.single_zero, map_zero]

abbrev RatModInt := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
def character (w : ℕ → ℕ) : Terms ℤ →+ RatModInt :=
  (QuotientAddGroup.mk' _).comp (fraction w)

lemma completion_kernel (hw : ∀ i, 2 ≤ w i) (x : Terms ℤ) :
    reduced hw ℤ x = 0 ↔ character w x = 0 := by
  rw [reduced_exact]
  change _ ↔ (↑(fraction w x) : RatModInt) = 0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  apply exists_congr
  intro a
  rw [circle_kernel hw, map_sub, sub_eq_zero, fraction_single, place,
    Nat.cast_one, div_one, zsmul_eq_mul, mul_one, eq_comm]

def quotientRange {F G H : Type} [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
    (f : F →+ G) (g : F →+ H) (hf : Function.Surjective f) (he : ∀ x, f x = 0 ↔ g x = 0) :
    G ≃+ g.range :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq
      (show f.ker = g.ker by ext x; exact he x)).trans (QuotientAddGroup.quotientKerEquivRange g))

def ext_circle (hw : ∀ i, 2 ≤ w i) :
    Ext.{0} (Circle w) (disc ℤ) 1 ≃+ (fraction w).range :=
  quotientRange _ _ (classes_onto (tower_mono hw)) (circle_kernel hw)

def ext_completion (hw : ∀ i, 2 ≤ w i) :
    Ext.{0} (Completion w) (disc ℤ) 1 ≃+ (character w).range :=
  quotientRange _ _ (reduced_onto hw) (completion_kernel hw)

theorem fraction_range (hw : ∀ i, 2 ≤ w i) (r : ℚ) :
    r ∈ (fraction w).range ↔ ∃ (i : ℕ) (a : ℤ), (a : ℚ) / place w i = r := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,a,h⟩ := normal w (fraction w) (fraction_move hw) x
    exact ⟨i,a,(fraction_single w i a).symm.trans h.symm⟩
  · rintro ⟨i,a,rfl⟩
    exact ⟨_,fraction_single w i a⟩

theorem character_range (hw : ∀ i, 2 ≤ w i) (r : RatModInt) :
    r ∈ (character w).range ↔
      ∃ (i : ℕ) (a : ℤ), (↑((a : ℚ) / place w i) : RatModInt) = r := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,a,h⟩ := (fraction_range hw (fraction w x)).mp ⟨x,rfl⟩
    exact ⟨i,a,congrArg (QuotientAddGroup.mk' _) h⟩
  · rintro ⟨i,a,rfl⟩
    exact ⟨Finsupp.single i a,congrArg (QuotientAddGroup.mk' _) (fraction_single w i a)⟩

end CondensedDeep
