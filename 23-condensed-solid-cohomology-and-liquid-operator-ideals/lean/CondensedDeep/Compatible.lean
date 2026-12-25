import CondensedDeep.LocalCoefficients

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {w : ℕ → ℕ}
local notation "S" => LiquidNullSequence.Seq
abbrev Level (w : ℕ → ℕ) (i : ℕ) := ZMod (place w i)
abbrev Rows (w : ℕ → ℕ) := ∀ i, Terms (Level w i)

def coherent (x : Rows w) : Prop :=
  ∀ i j, transition w i (x (i+1) j) = x i j

def rows (f : ProdZ ⟶ Completion w) : Rows w :=
  fun i => coeff _ (f ≫ reduction w i)

lemma rows_coherent (f : ProdZ ⟶ Completion w) : coherent (rows f) := by
  intro i j
  have he (k : ℕ) : rows f k j = residues (etaLift ≫ f) k (OnePoint.some j) := by
    rw [residues,Category.assoc]
    rfl
  rw [he,he]
  exact residues_compatible _ _ _

lemma reduction_ext (hw : ∀ i, 2 ≤ w i) {X : LightCondAb} {f g : X ⟶ Completion w}
    (h : ∀ i, f ≫ reduction w i = g ≫ reduction w i) : f = g := by
  apply hom_ext_freeSections
  intro T u
  apply sub_eq_zero.mp
  apply reductions_separate hw
  intro i
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc, h, sub_self]

lemma rows_ext (hw : ∀ i, 2 ≤ w i) {f g : ProdZ ⟶ Completion w}
    (h : ∀ i j, rows f i j = rows g i j) : f = g :=
  reduction_ext hw fun i => coeff_injective (Finsupp.ext (h i))

lemma rows_surjective (hw : ∀ i, 2 ≤ w i) (x : Rows w) (hx : coherent x) :
    ∃ f : ProdZ ⟶ Completion w, rows f = x := by
  let g (i : ℕ) := (hom_prodZ_discrete_equiv (Level w i)).symm (x i)
  have hg (i : ℕ) (j : ℕ) : traceLC (g i) (OnePoint.some j) = x i j :=
    DFunLike.congr_fun ((hom_prodZ_discrete_equiv (Level w i)).apply_symm_apply (x i)) j
  let y : Family w S := fun i => traceLC (g i)
  have hy : Compatible y := by
    intro i t
    change transition w i (traceLC (g (i+1)) t) = traceLC (g i) t
    induction t using OnePoint.rec with
    | infty => rw [traceLC_inf,traceLC_inf,map_zero]
    | coe j => rw [hg, hg]; exact hx _ _
  obtain ⟨v,hv⟩ := residues_surjective hw hy
  have hb : base ≫ v = 0 := by
    apply reductions_separate hw
    intro i
    apply (readLC Point).injective
    apply LocallyConstant.ext
    intro t
    rw [Category.assoc, readLC_pull, map_zero (readLC Point (A := ZMod _))]
    change residues v i OnePoint.infty = 0
    rw [hv]
    exact traceLC_inf _
  obtain ⟨f,hf⟩ := (unitSequence_universal (completion_solid hw)).surjective
    (cokernel.desc base v hb)
  change eta ≫ f = cokernel.desc base v hb at hf
  have hfv : etaLift ≫ f = v := by rw [← eta_π, Category.assoc, hf, cokernel.π_desc]
  refine ⟨f, ?_⟩
  funext i
  apply Finsupp.ext
  intro j
  change readLC S (etaLift ≫ f ≫ reduction w i) (OnePoint.some j) = _
  rw [← Category.assoc, hfv]
  exact (congrArg (fun z : Family w S => z i (OnePoint.some j)) hv).trans (hg i j)

lemma rows_radix (p : ℕ) (f : ProdZ ⟶ Completion w) (i j : ℕ) :
    rows (radix (fun _ => p) ≫ f) i j = rows f i (j+1) - p • rows f i j := by
  unfold rows
  rw [Category.assoc, transpose_radix]

lemma lift_rows (hw : ∀ i, 2 ≤ w i) (p : ℕ)
    (solve : ∀ x : Rows w, coherent x → ∃ y : Rows w, coherent y ∧
      ∀ i j, y i (j+1) - p • y i j = x i j)
    (hp : 2 ≤ p) : Subsingleton (Ext.{0} (Adic p) (Completion w) 1) := by
  have hs : ∀ f : ProdZ ⟶ Completion w, ∃ g, radix (fun _ => p) ≫ g = f := by
    intro f
    obtain ⟨y,hy,he⟩ := solve (rows f) (rows_coherent f)
    obtain ⟨g,hg⟩ := rows_surjective hw y hy
    refine ⟨g, rows_ext hw ?_⟩
    intro i j
    rw [rows_radix, hg, he]
  have hd := radix_mono (w := fun _ => p) (fun _ => hp)
  have hz (e : Ext.{0} (Adic p) (Completion w) 1) : e = 0 := by
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (presentation_exact hd) _ e
      ((prod_ext (completion_solid hw) 0).elim _ _) (show 1 + 0 = 1 from rfl)
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    obtain ⟨g,rfl⟩ := hs f
    rw [← hu, ← Ext.mk₀_comp_mk₀]
    exact (presentation_exact hd).extClass_comp_assoc (Ext.mk₀ g)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end CondensedDeep
