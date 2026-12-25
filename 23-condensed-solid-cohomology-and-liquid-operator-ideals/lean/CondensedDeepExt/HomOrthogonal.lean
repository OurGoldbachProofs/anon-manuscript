import CondensedDeep.Cohomology
import CondensedDeep.DiscreteExt

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {w v : ℕ → ℕ} {M : LightCondAb}

/-- Tensoring a group of bounded exponent with the rationals kills it. -/
lemma rational_tensor_annihilated {A : Type} [AddCommGroup A] {m : ℕ}
    (hm : m ≠ 0) (h : ∀ a : A, m • a = 0) (x : ℚ ⊗[ℤ] A) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    have he : (m : ℤ) • (r / m) = r := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ (by exact_mod_cast hm)]
    rw [← he, TensorProduct.smul_tmul, natCast_zsmul, h, TensorProduct.tmul_zero]
  | add x y ih ij => rw [ih, ij, add_zero]

lemma finite_orthogonal (hw : ∀ i, 2 ≤ w i) (i : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient (disc (Level w i)) 1) := by
  let e := ext_adelic_quotient_discrete (Level w i)
  have h (a : Level w i) : place w i • a = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact ⟨fun a b => e.injective ((rational_tensor_annihilated (place_pos hw i).ne' h _).trans
    (rational_tensor_annihilated (place_pos hw i).ne' h _).symm)⟩

lemma orthogonal_hom (v : ℕ → ℕ) (hw : ∀ i, 2 ≤ w i) :
    Subsingleton (Circle v ⟶ Completion w) :=
  ⟨fun _ _ => reduction_ext hw (fun _ => (hom_circle_zero v _).elim _ _)⟩

lemma height_one {d : ProdZ ⟶ ProdZ} (hd : Mono d) (hM : IsLightSolid M)
    (hs : ∀ f : ProdZ ⟶ M, ∃ g, d ≫ g = f) : Subsingleton (Ext.{0} (cokernel d) M 1) := by
  have hz (e : Ext.{0} (cokernel d) M 1) : e = 0 := by
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (presentation_exact hd) M e
      ((prod_ext hM 0).elim _ _) (show 1 + 0 = 1 from rfl)
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    obtain ⟨g,rfl⟩ := hs f
    rw [← hu, ← Ext.mk₀_comp_mk₀]
    exact (presentation_exact hd).extClass_comp_assoc (Ext.mk₀ g)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma rows_tower_zero (f : ProdZ ⟶ Completion w) (i : ℕ) :
    rows (tower v ≫ f) i 0 = rows f i 0 := by
  unfold rows
  rw [Category.assoc, transpose_zero]

lemma rows_tower_step (f : ProdZ ⟶ Completion w) (i j : ℕ) :
    rows (tower v ≫ f) i (j+1) = rows f i (j+1) - v j • rows f i j := by
  unfold rows
  rw [Category.assoc, transpose_succ]

/-- For a full factorial source, the unique finite-support solutions at all
finite levels glue. No Mittag-Leffler condition on the Hom groups is needed. -/
lemma lift_factorial (hw : ∀ i, 2 ≤ w i) (f : ProdZ ⟶ Completion w) :
    ∃ g, tower factorialBase ≫ g = f := by
  choose k hk using fun i => (classes_ker (tower_mono factorial_lower) (rows f i)).mp
    ((finite_orthogonal hw i).elim _ _)
  let y : Rows w := fun i => coeff _ (k i)
  have hz (i) : y i 0 = rows f i 0 := by rw [← hk, transpose_zero]
  have hs (i j) : y i (j+1) - factorialBase j • y i j = rows f i (j+1) := by
    rw [← hk, transpose_succ]
  have hc : coherent y := by
    intro i j
    induction j with
    | zero => rw [hz,hz]; exact rows_coherent f _ _
    | succ j ih =>
      rw [sub_eq_iff_eq_add.mp (hs _ _), sub_eq_iff_eq_add.mp (hs i _), map_add,
        map_nsmul, ih, rows_coherent f i (j+1)]
  obtain ⟨g,hg⟩ := rows_surjective hw y hc
  refine ⟨g, rows_ext hw ?_⟩
  rintro i (_ | j)
  · rw [rows_tower_zero, hg, hz]
  · rw [rows_tower_step, hg, hs]

theorem quotient_completion_ext (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient (Completion w) (n+1)) := by
  cases n with
  | zero => exact height_one (tower_mono factorial_lower) (completion_solid hw) (lift_factorial hw)
  | succ n => exact presented_ext_high (tower_mono factorial_lower) (completion_solid hw) n

theorem quotient_completion_orthogonal (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient (Completion w) n) := by
  cases n with
  | zero => exact ⟨fun _ _ => Ext.addEquiv₀.injective ((orthogonal_hom _ hw).elim _ _)⟩
  | succ n => exact quotient_completion_ext hw n

end CondensedDeepExt
