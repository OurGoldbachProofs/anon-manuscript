module
public import EffectiveModularCurvesAndIsogenies.CuspOrbitCount
public import EffectiveModularCurvesAndIsogenies.EllipticFixedLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

def rotation (b : ℕ) : SL(2, ℤ) :=
  ⟨!![0,-1;1,(b:ℤ)],by simp [Matrix.det_fin_two]⟩

theorem first_rotations : rotation 0 = S ∧ rotation 1 = S*T := by
  constructor <;> apply Matrix.SpecialLinearGroup.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide +kernel

def rotationFixed (b n : ℕ) := {x : Sheets n // rotation b • x = x}

theorem fixed_sheet_iff (b n : ℕ) (A : SL(2, ℤ)) :
    rotation b • (QuotientGroup.mk A : Sheets n) = QuotientGroup.mk A ↔
    (A 0 0 : ZMod n)^2 + b*(A 0 0 : ZMod n)*(A 1 0 : ZMod n) + (A 1 0 : ZMod n)^2 = 0 := by
  change (QuotientGroup.mk (rotation b * A) : Sheets n) = QuotientGroup.mk A ↔ _
  rw [sheet_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd, coe_mul, (Matrix.two_mul_expl _ _).1,
    (Matrix.two_mul_expl _ _).2.2.1]
  change (((0*A 0 0 + -1*A 1 0)*A 1 0 - (1*A 0 0 + (b:ℤ)*A 1 0)*A 0 0 : ℤ) :
    ZMod n) = 0 ↔ _
  push_cast
  constructor <;> intro h <;> linear_combination -h

theorem fixed_chart {R : Type*} [CommRing R] (b : ℕ) (x y : R)
    (hp : IsCoprime y x) (h : x^2 + b*x*y + y^2 = 0) :
    ∃ z : R, fixedForm b z = 0 ∧ z*y = x := by
  obtain ⟨u,v,hp⟩ := hp
  let w := u^2*y+2*u*v*x-v^2*(b*x+y)
  have hw : w*y = 1 := by
    unfold w
    linear_combination (u*y+v*x+1)*hp - v^2*h
  refine ⟨x*w, ?_, by rw [mul_assoc,hw,mul_one]⟩
  unfold fixedForm
  linear_combination w^2*h - (w*y+1+b*x*w)*hw

theorem rotation_fixes (n : ℕ) (hn : 0 < n) (b : ℕ) :
    Nat.card (rotationFixed b n) = fixedCount b n := by
  have : NeZero n := ⟨hn.ne'⟩
  let rep (x : ZMod n) : SL(2, ℤ) := ⟨!![(x.val:ℤ),-1;1,0], by simp [Matrix.det_fin_two]⟩
  have top (x : ZMod n) : ((rep x) 0 0 : ZMod n) = x := by
    change ((x.val:ℤ) : ZMod n) = x
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have bot (x : ZMod n) : ((rep x) 1 0 : ZMod n) = 1 := Int.cast_one
  let f : {x : ZMod n // fixedForm b x = 0} → rotationFixed b n := fun x =>
    ⟨QuotientGroup.mk (rep x.val), by
      rw [fixed_sheet_iff, top, bot, mul_one, one_pow]
      exact x.property⟩
  have eq (x : ZMod n) (A : SL(2, ℤ)) :
      (QuotientGroup.mk (rep x) : Sheets n) = QuotientGroup.mk A ↔
      x * (A 1 0 : ZMod n) = A 0 0 := by
    rw [sheet_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
      Int.cast_mul, top, bot, one_mul, sub_eq_zero]
  have hi : Function.Injective f := by
    intro x y h
    have he := (eq x.val (rep y.val)).mp (congrArg Subtype.val h)
    rw [top,bot,mul_one] at he
    exact Subtype.ext he
  have hs : Function.Surjective f := by
    rintro ⟨t,h⟩
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective t
    have hp : IsCoprime (A 1 0 : ZMod n) (A 0 0 : ZMod n) := by
      obtain ⟨u,v,hp⟩ := primitive_column A
      exact ⟨u,v,by exact_mod_cast congrArg (fun a : ℤ => (a : ZMod n)) hp⟩
    obtain ⟨z,hz,he⟩ := fixed_chart b _ _ hp ((fixed_sheet_iff b n A).mp h)
    exact ⟨⟨z,hz⟩,Subtype.ext ((eq z A).mpr he)⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm

#print axioms first_rotations
#print axioms fixed_sheet_iff
#print axioms fixed_chart
#print axioms rotation_fixes
end EffectiveModularCurvesAndIsogenies
