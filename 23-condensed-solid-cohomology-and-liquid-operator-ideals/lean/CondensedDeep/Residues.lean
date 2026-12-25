import CondensedDeep.Fractions
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

local notation "Fr" => LiquidNullSequence.Free
variable {T U : LightProfinite.{0}} {w : ℕ → ℕ}

/-- Taking the first n digits with possibly unbounded signed coefficients. -/
def prefixSum (w : ℕ → ℕ) (x : ℕ → LocallyConstant T ℤ) : ℕ → LocallyConstant T ℤ
  | 0 => 0
  | n+1 => prefixSum w x n + place w n • x n

lemma prefix_eval (w : ℕ → ℕ) (x : ℕ → LocallyConstant T ℤ) (i : ℕ) (t : T) :
    prefixSum w x (i+1) t = prefixSum w x i t + (place w i : ℤ) * x i t := by
  rw [prefixSum, LocallyConstant.add_apply, LocallyConstant.smul_apply, nsmul_eq_mul]

lemma prefix_add (w : ℕ → ℕ) (x y : ℕ → LocallyConstant T ℤ) (n : ℕ) :
    prefixSum w (x+y) n = prefixSum w x n + prefixSum w y n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, prefixSum, prefixSum, ih, Pi.add_apply, smul_add]; abel

lemma prefix_pull (w : ℕ → ℕ) (f : Fr T ⟶ ProdZ) (p : U ⟶ T) (n : ℕ) (u : U) :
    prefixSum w (prodCoeffs U (freeProfinite.map p ≫ f)) n u =
      prefixSum w (prodCoeffs T f) n (p u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefix_eval, prefix_eval, ih, prodCoeffs_natural_apply]

def truncateTo (w : ℕ → ℕ) (i : ℕ) (T : LightProfinite.{0}) :
    (Fr T ⟶ ProdZ) →+ (Fr T ⟶ disc (ZMod (place w i))) :=
  AddMonoidHom.mk' (fun f => (readLC T).symm
    ((prefixSum w (prodCoeffs T f) i).map (fun a : ℤ => (a : ZMod (place w i))))) (by
      intro f g
      rw [map_add, prefix_add, ← map_add]
      congr 1
      apply LocallyConstant.ext
      intro t
      exact Int.cast_add _ _)

lemma truncate_eval (w : ℕ → ℕ) (i : ℕ) (f : Fr T ⟶ ProdZ) (t : T) :
    readLC T (truncateTo w i T f) t = ((prefixSum w (prodCoeffs T f) i t : ℤ) : ZMod (place w i)) := by
  let g := (prefixSum w (prodCoeffs T f) i).map (fun a : ℤ => (a : ZMod (place w i)))
  change readLC T ((readLC T).symm g) t = _
  rw [AddEquiv.apply_symm_apply]
  rfl

lemma truncate_pull (w : ℕ → ℕ) (i : ℕ) (p : U ⟶ T) (f : Fr T ⟶ ProdZ) :
    truncateTo w i U (freeProfinite.map p ≫ f) = freeProfinite.map p ≫ truncateTo w i T f := by
  apply (readLC U).injective
  apply LocallyConstant.ext
  intro u
  rw [readLC_pull, truncate_eval, truncate_eval, prefix_pull]

def digitMap (w : ℕ → ℕ) (i : ℕ) : ProdZ ⟶ disc (ZMod (place w i)) :=
  homOfFreeSections (truncateTo w i) (truncate_pull w i)

lemma digitMap_eval (w : ℕ → ℕ) (i : ℕ) (f : Fr T ⟶ ProdZ) (t : T) :
    readLC T (f ≫ digitMap w i) t = ((prefixSum w (prodCoeffs T f) i t : ℤ) : ZMod (place w i)) := by
  rw [digitMap, homOfFreeSections_spec, truncate_eval]

lemma tower_coeff (w : ℕ → ℕ) (f : Fr T ⟶ ProdZ) (i : ℕ) (t : T) :
    prodCoeffs T (f ≫ tower w) i t =
      prodCoeffs T f i t - (w i : ℤ) * prodCoeffs T f (i+1) t := by
  rw [prodCoeffs_apply, Category.assoc, tower_proj, Preadditive.comp_sub,
    Preadditive.comp_nsmul, map_sub (unitCoeffs T), map_nsmul (unitCoeffs T),
    LocallyConstant.sub_apply, LocallyConstant.smul_apply, nsmul_eq_mul]
  rfl

lemma tower_prefix (w : ℕ → ℕ) (f : Fr T ⟶ ProdZ) (i : ℕ) (t : T) :
    prefixSum w (prodCoeffs T (f ≫ tower w)) i t =
      prodCoeffs T f 0 t - (place w i : ℤ) * prodCoeffs T f i t := by
  induction i with
  | zero => simp [prefixSum,place]
  | succ i ih =>
    rw [prefix_eval, ih, tower_coeff, place, Nat.cast_mul]; ring

lemma radix_killed (w : ℕ → ℕ) (i : ℕ) : radix w ≫ digitMap w i = 0 := by
  apply hom_ext_freeSections
  intro T f
  rw [comp_zero, ← Category.assoc]
  apply (readLC T).injective
  apply LocallyConstant.ext
  intro t
  rw [digitMap_eval, radix, ← Category.assoc, tower_prefix, prodCoeffs_apply T (f ≫ right) 0,
    Category.assoc, right_zero, comp_zero, map_zero (unitCoeffs T), map_zero (readLC T (A := ZMod _))]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  change _ ∣ (0 : ℤ) - _
  rw [zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

def reduction (w : ℕ → ℕ) (i : ℕ) : Completion w ⟶ disc (ZMod (place w i)) :=
  cokernel.desc (radix w) (digitMap w i) (radix_killed w i)

lemma reduction_eval (w : ℕ → ℕ) (i : ℕ) (f : Fr T ⟶ ProdZ) (t : T) :
    readLC T ((f ≫ cokernel.π (radix w)) ≫ reduction w i) t =
    ((prefixSum w (prodCoeffs T f) i t : ℤ) : ZMod (place w i)) := by
  rw [Category.assoc, reduction, cokernel.π_desc, digitMap_eval]

end CondensedDeep
