import CondensedFrontier.StageAdic
import CondensedFrontier.StagePower

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

attribute [local instance] copies_limits copies_colimits power_add
variable {p : ℕ}

omit [HasDerivedCategory LightCondAb] in
lemma compare_reads {X X' Y Y' : A}
    (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g]
    (a : ℕ → (X ⟶ Y)) (b : ℕ → (X' ⟶ Y'))
    (hn : ∀ i, f ≫ b i = a i ≫ g) (V : A)
    (ha : Function.Bijective (fun u : V ⟶ X => fun i => u ≫ a i)) :
    Function.Bijective (fun u : V ⟶ X' => fun i => u ≫ b i) := by
  constructor
  · intro u v he
    apply (cancel_mono (inv f)).mp
    apply ha.1
    funext i
    apply (cancel_mono g).mp
    change ((u ≫ inv f) ≫ a i) ≫ g = ((v ≫ inv f) ≫ a i) ≫ g
    simp only [Category.assoc,← hn,IsIso.inv_hom_id_assoc]
    exact congrFun he i
  intro c
  obtain ⟨u,hu⟩ := ha.2 (fun i => c i ≫ inv g)
  refine ⟨u ≫ f,funext fun i => ?_⟩
  have h : u ≫ a i = c i ≫ inv g := congrFun hu i
  change (u ≫ f) ≫ b i = _
  rw [Category.assoc,hn,← Category.assoc,h,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma stage_right (hp : 2 ≤ p) {X : A} (h : IsZero (D₀ X ⊗ D₀ (diagonalQuotient p)))
    (hr : ReadsAll (Solid.coeff (D₀ X) 0)) (V : A) :
    Function.Bijective (fun f : V ⟶ (Solid.coeff (D₀ X) 0).obj (series p) =>
      fun i : ℕ => f ≫ (Solid.coeff (D₀ X) 0).map (coord (Adic p) i)) := by
  let F := Solid.coeff (D₀ X) 0
  let d : Z ⟶ Adic p := diagonal (fixedBase p)
  let u : ProdZ ⟶ series p := powerFunctor.map d
  let H := embedSolid ⋙ homologyFunctor A 0
  have : IsIso (D₀ X ◁ fromHeart.map d) :=
    (covanish _ (diagonal_sequence (w := fixedBase p) (fun _ => hp))).mp h
  have : IsIso (D₀ X ◁ fromHeart.map u) := expand_diagonal hp h
  have : IsIso (F.map d) := inferInstanceAs (IsIso (H.map (D₀ X ◁ fromHeart.map d)))
  have : IsIso (F.map u) := inferInstanceAs (IsIso (H.map (D₀ X ◁ fromHeart.map u)))
  refine compare_reads (F.map u) (F.map d) (fun i => F.map (prodπ i))
    (fun i => F.map (coord (Adic p) i)) ?_ V (hr V)
  intro i
  rw [← F.map_comp,← F.map_comp]
  exact congrArg F.map (power_coord d i)

lemma stage_left (hp : 2 ≤ p) (V : A) :
    Function.Bijective (fun f : V ⟶ (Solid.coeff (D₀ (series p)) 0).obj (series p) =>
      fun i : ℕ => f ≫ (embedSolid ⋙ homologyFunctor A 0).map
        (fromHeart.map (coord (Adic p) i) ▷ D₀ (series p))) := by
  let H := embedSolid ⋙ homologyFunctor A 0
  let X := D₀ (series p)
  let Y := D₀ (Adic p)
  have hr := stage_right hp (series_zero hp)
    (grid_reads (radix_mono (w := fixedBase p) (fun _ => hp))) V
  refine compare_reads (H.map (β_ X X).hom) (H.map (β_ X Y).hom)
    (fun i => H.map (X ◁ fromHeart.map (coord (Adic p) i)))
    (fun i => H.map (fromHeart.map (coord (Adic p) i) ▷ X)) ?_ V hr
  intro i
  rw [← H.map_comp,← H.map_comp]
  exact congrArg H.map (BraidedCategory.braiding_naturality_right _ _).symm

/-- Two simultaneous projections are jointly universal on the derived degree zero
of the tensor square. The maps are the actual tensor products of the coordinates. -/
theorem stage_reads (hp : 2 ≤ p) (V : A) :
    Function.Bijective (fun f : V ⟶ (Solid.coeff (D₀ (series p)) 0).obj (series p) =>
      fun i j : ℕ => f ≫ (embedSolid ⋙ homologyFunctor A 0).map
        (fromHeart.map (coord (Adic p) i) ⊗ₘ fromHeart.map (coord (Adic p) j))) := by
  have hr := stage_right hp (adic_zero hp)
    (presented_reads (radix_mono (w := fixedBase p) (fun _ => hp))) V
  have hc := (Function.Bijective.piMap (fun _ : ℕ => hr)).comp (stage_left hp V)
  simp only [MonoidalCategory.tensorHom_def,Functor.map_comp,← Category.assoc]
  exact hc

end CondensedFrontier.Tensor
