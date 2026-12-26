import CondensedFrontier.Shift
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Division
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

variable {p : ℕ} {X Y : A}

/-- Geometric series in a complete target, evaluated as a unique solution. -/
def Complete (p : ℕ) (Y : A) : Prop :=
  ∀ X : A, Function.Bijective (fun u : ℕ → (X ⟶ Y) => fun i => u i - p • u (i+1))

lemma adic_complete (hp : 2 ≤ p) : Complete p (Adic p) := by
  have := difference_iso hp
  intro X
  let e := projections X (Adic p)
  rw [← Function.Bijective.of_comp_iff _ e.bijective]
  have h := (isIso_iff_yoneda_map_bijective _).mp this X
  convert e.bijective.comp h using 1 <;> try rfl
  funext u i
  change u ≫ coord _ i - p • (u ≫ coord _ (i+1)) = (u ≫ _) ≫ coord _ i
  rw [Category.assoc,difference_coord,Preadditive.comp_sub,Preadditive.comp_nsmul]

lemma product_complete (h : Complete p Y) : Complete p (productSpace Y) := by
  intro X
  constructor
  · intro u v e
    have he (j : ℕ) : (fun i => u i ≫ coord Y j) = (fun i => v i ≫ coord Y j) := by
      apply (h X).1
      funext i
      have k := congrArg (· ≫ coord Y j) (congrFun e i)
      simpa only [Preadditive.sub_comp,Preadditive.nsmul_comp] using k
    funext i
    apply Pi.hom_ext
    exact fun j => congrFun (he j) i
  intro b
  choose u hu using fun j => (h X).2 (fun i => b i ≫ coord Y j)
  refine ⟨fun i => assemble (fun j => u j i),?_⟩
  funext i
  apply Pi.hom_ext
  intro j
  change (assemble _ - p • assemble _) ≫ coord Y j = b i ≫ coord Y j
  rw [Preadditive.sub_comp,Preadditive.nsmul_comp,assemble_coord,assemble_coord]
  exact congrFun (hu j) i

/-- No commutativity assumption on the operator algebra is needed. -/
theorem geometric (h : Complete p Y) (R : Y ⟶ Y) : IsIso (𝟙 Y - p • R) := by
  apply (isIso_iff_yoneda_map_bijective _).mpr
  intro X
  let orbit (u : X ⟶ Y) : ℕ → (X ⟶ Y) := Nat.rec u (fun _ v => v ≫ R)
  have step (u : X ⟶ Y) (i : ℕ) : orbit u (i+1) = orbit u i ≫ R := rfl
  have eq (u : X ⟶ Y) (i : ℕ) :
      orbit u i - p • orbit u (i+1) = orbit (u ≫ (𝟙 Y - p • R)) i := by
    induction i with
    | zero => rw [Preadditive.comp_sub,Category.comp_id,Preadditive.comp_nsmul]; rfl
    | succ i ih =>
      rw [step (u ≫ _) i,← ih,Preadditive.sub_comp,Preadditive.nsmul_comp]
  constructor
  · intro u v e
    have k : orbit u = orbit v := (h X).1 (funext fun i =>
      (eq u i).trans ((congrArg (fun a => orbit a i) e).trans (eq v i).symm))
    exact congrFun k 0
  intro b
  obtain ⟨v,hv⟩ := (h X).2 (orbit b)
  have k : (fun i => v i ≫ R) = (fun i => v (i+1)) := by
    apply (h X).1
    funext i
    change v i ≫ R - p • (v (i+1) ≫ R) = v (i+1) - p • v (i+1+1)
    rw [← Preadditive.nsmul_comp,← Preadditive.sub_comp,
      show v i - p • v (i+1) = _ from congrFun hv i,
      show v (i+1) - p • v (i+1+1) = _ from congrFun hv (i+1)]
  refine ⟨v 0,?_⟩
  change v 0 ≫ _ = b
  rw [Preadditive.comp_sub,Category.comp_id,Preadditive.comp_nsmul,
    show v 0 ≫ R = v (0+1) from congrFun k 0]
  exact congrFun hv 0

theorem series_unit (hp : 2 ≤ p) (g : series p ⟶ series p) :
    IsIso (𝟙 (series p) + p • g) := by
  simpa only [smul_neg,sub_neg_eq_add] using geometric (product_complete (adic_complete hp)) (-g)

end CondensedApex.Division
