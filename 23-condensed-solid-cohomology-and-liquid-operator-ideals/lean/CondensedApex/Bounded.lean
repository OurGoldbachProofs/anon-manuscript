import CondensedApex.NullRigidity
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Field
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedAnalytic.LiquidTheory CategoryTheory.Abelian CondensedApex.Division
local notation "F₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X : A} {G : Type} [AddCommGroup G]

def CompleteWeights (w : ℕ → ℕ) (X : A) : Prop :=
  ∀ Y : A, Function.Bijective (fun x : ℕ → (Y ⟶ X) => fun i => x i - w i • x (i+1))

variable {w : ℕ → ℕ}

/-- A diagonal interpolation with no compactness or countability condition on X. -/
lemma interpolate (h : CompleteWeights w X) (b : ℕ → Points X) :
    ∃ u : ProdZ ⟶ X, ∀ i, dirac i ≫ u = Carry.interval w 0 i • b i := by
  let z := fun i => prodπ i ≫ atUnit.inv ≫ b i
  obtain ⟨v,hv⟩ := (h ProdZ).2 z
  refine ⟨v 0,fun j => ?_⟩
  let y : ℕ → Points X := fun i => if i ≤ j then Carry.interval w i (j-i) • b j else 0
  have hy (i : ℕ) : y i - w i • y (i+1) = if j = i then b i else 0 := by
    unfold y
    rcases lt_trichotomy i j with hi | hi | hi
    · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega),
        show j-i = j-(i+1)+1 by omega,Carry.interval,mul_smul,sub_self]
    · subst i
      simp [Carry.interval]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        smul_zero,sub_zero]
  have he : (fun i => dirac j ≫ v i) = y := by
    apply (h F₀).1
    funext i
    change dirac j ≫ v i - w i • (dirac j ≫ v (i+1)) = y i - w i • y (i+1)
    rw [← Preadditive.comp_nsmul,← Preadditive.comp_sub,
      show v i - w i • v (i+1) = z i from congrFun hv i,hy]
    change dirac j ≫ coord Z i ≫ _ = _
    rw [← dirac_single,← Category.assoc,Category.assoc atUnit.hom,single_coord]
    split
    · rw [Category.comp_id,Iso.hom_inv_id_assoc]
    · rw [comp_zero,zero_comp]
  simpa only [y,Nat.zero_le,ite_true,Nat.sub_zero] using congrFun he 0

lemma discrete_test (f : X ⟶ disc G)
    (h : ∀ u : Points X, readLC Point (u ≫ f) PUnit.unit = 0) : f = 0 := by
  apply hom_ext_freeSections
  intro T u
  apply (readLC T).injective
  rw [comp_zero,map_zero]
  apply LocallyConstant.ext
  intro t
  let a : Point ⟶ T := CompHausLike.ofHom _ ⟨fun _ => t,continuous_const⟩
  have he := h (freeProfinite.map a ≫ u)
  rw [Category.assoc,readLC_pull] at he
  exact he

theorem weighted_bound (h : CompleteWeights w X) (f : X ⟶ disc G) :
    ∃ i : ℕ, Carry.interval w 0 i • f = 0 := by
  by_contra! bad
  have he (i : ℕ) : ∃ u : Points X, readLC Point (u ≫ (Carry.interval w 0 i • f)) PUnit.unit ≠ 0 := by
    by_contra! no
    exact bad i (discrete_test _ no)
  choose b hb using he
  obtain ⟨u,hu⟩ := interpolate h b
  let v := coeff G (u ≫ f)
  obtain ⟨i,hi⟩ := Set.infinite_univ (α := ℕ) |>.exists_notMem_finset v.support
  have hz : v i = 0 := Finsupp.notMem_support_iff.mp hi.2
  unfold v at hz
  rw [coeff_dirac,← Category.assoc,hu,Preadditive.nsmul_comp,← Preadditive.comp_nsmul] at hz
  exact hb i hz

theorem bounded (h : Complete p X) (f : X ⟶ disc G) : ∃ i : ℕ, p^i • f = 0 := by
  simpa only [Carry.interval_fixed] using weighted_bound (w := fun _ => p) h f

theorem denominator (h : Complete p X) (f : X ⟶ LocalField p) :
    ∃ i : ℕ, ∃ g : X ⟶ Adic p, g ≫ localFromH p = p^i • f := by
  obtain ⟨i,hi⟩ := bounded h (f ≫ localToD p)
  rw [← Preadditive.nsmul_comp] at hi
  have := (local_exact_h p).mono_f
  exact ⟨i,_,(local_exact_h p).exact.lift_f _ hi⟩

theorem integral_denominator (hp : 2 ≤ p) (f : integral p ⟶ LocalField p) :
    ∃ i : ℕ, ∃ g : integral p ⟶ Adic p, g ≫ localFromH p = p^i • f :=
  denominator (Corona.null_complete (adic_complete hp)) f

end CondensedApex.Field
