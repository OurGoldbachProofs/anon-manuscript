import TensorRigidity.PencilWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K : Type*} [Field K]

/-- The two updates have leaf coefficients respectively (0,1,...,1)
and (1,0,-1,...), indexed by the projective line. -/
def slope (K : Type*) [Field K] (i : Option K) : K := i.elim 0 (fun _ => 1)
def intercept (K : Type*) [Field K] (i : Option K) : K := i.elim 1 (fun a => -a)

variable (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J]
variable [Fintype K] [DecidableEq K]

theorem update_ranks (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (star J (slope K)).rank = Fintype.card K + 1 ∧
    (star J (intercept K)).rank = Fintype.card K + 1 := by
  rw [star_one_missing J (slope K) none (by intro i; cases i <;> simp [slope]),
    star_one_missing J (intercept K) (some 0) (by intro i; cases i <;> simp [intercept]),
    Fintype.card_option]
  exact ⟨rfl, rfl⟩

theorem base_nonzero (z w : K) (h : z ≠ 0 ∨ w ≠ 0) :
    (z • star J (slope K) + w • star J (intercept K)).rank = Fintype.card K + 1 := by
  rw [← star_linear, ← Fintype.card_option]
  by_cases hw : w = 0
  · subst w
    have hz : z ≠ 0 := h.resolve_right (not_not.mpr rfl)
    apply star_one_missing J _ none
    intro i
    cases i <;> simp [slope, intercept, hz]
  apply star_one_missing J _ (some (z / w))
  intro i
  cases i with
  | none => simp [slope, intercept, hw]
  | some a =>
    simp only [slope, intercept, Option.elim_some, mul_one, mul_neg,
      ← sub_eq_add_neg, sub_eq_zero, Option.some.injEq, eq_div_iff hw]
    rw [mul_comm w, eq_comm]

theorem base_max (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    IsGreatest (Set.range fun x : K × K =>
      (x.1 • star J (slope K) + x.2 • star J (intercept K)).rank) (Fintype.card K + 1) := by
  refine ⟨⟨(1,0), base_nonzero J 1 0 (.inl one_ne_zero)⟩, ?_⟩
  rintro _ ⟨⟨z,w⟩,rfl⟩
  by_cases h : z ≠ 0 ∨ w ≠ 0
  · exact (base_nonzero J z w h).le
  push Not at h
  simp [h.1, h.2]

theorem extended_star {F : Type*} [Field F] (g : K →+* F) (x y : F)
    (hy : y ≠ 0) (hx : ∀ a, x ≠ y * g a) :
    (x • (star J (slope K)).map g +
      y • (star J (intercept K)).map g).rank = Fintype.card K + 2 := by
  rw [star_map, star_map, ← star_linear, star_full, Fintype.card_option]
  intro i
  cases i with
  | none =>
    simp only [Function.comp_apply, slope, intercept, Option.elim_none, map_zero,
      map_one, mul_zero, mul_one, zero_add]
    exact hy
  | some a =>
    simp only [Function.comp_apply, slope, intercept, Option.elim_some, map_one,
      map_neg, mul_one, mul_neg, ← sub_eq_add_neg, Ne, sub_eq_zero]
    exact hx a

theorem generic_star (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    let g : K →+* RatFunc (RatFunc K) := RatFunc.C.comp RatFunc.C
    ((RatFunc.X : RatFunc (RatFunc K)) • (star J (slope K)).map g +
      (RatFunc.C (RatFunc.X : RatFunc K)) • (star J (intercept K)).map g).rank =
        Fintype.card K + 2 := by
  apply extended_star
  · exact (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr RatFunc.X_ne_zero
  intro a
  rw [RingHom.comp_apply, ← map_mul, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C]
  exact (RatFunc.algebraMap_injective (RatFunc K)).ne (Polynomial.X_ne_C _)

end TensorRigidity.Pencil
