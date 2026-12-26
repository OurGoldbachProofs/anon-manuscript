import CondensedApex.NullRigidity
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

open CondensedApex.Division
variable {p : ℕ}

abbrev unitAt (p i : ℕ) : Points (integral p) := basis i ≫ generators p

theorem rigidity (hp : 2 ≤ p) (f : integral p ⟶ series p)
    (inj : Function.Injective (fun x : Points (integral p) => x ≫ f))
    (im : ∀ x : Points (series p), (∃ u, u ≫ f = x) ↔ ∃ u, u ≫ embedding p = x) :
    ∃ e : integral p ≅ integral p, e.hom ≫ f = embedding p := by
  have c := dense hp (null_complete (adic_complete hp))
  have b := dense hp (product_complete (adic_complete hp))
  choose x hx using fun i => (im (unitAt p i ≫ embedding p)).mpr ⟨_,rfl⟩
  choose y hy using fun i => (im (unitAt p i ≫ f)).mp ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := c.2 x
  obtain ⟨d,hd⟩ := c.2 y
  have i : a ≫ f = embedding p := by
    apply b.1
    funext j
    change unitAt p j ≫ a ≫ f = _
    rw [← Category.assoc,show unitAt p j ≫ a = x j from congrFun ha j]
    exact hx j
  have r : d ≫ embedding p = f := by
    apply b.1
    funext j
    change unitAt p j ≫ d ≫ embedding p = _
    rw [← Category.assoc,show unitAt p j ≫ d = y j from congrFun hd j]
    exact hy j
  have := embedding_mono hp
  have t : a ≫ d = 𝟙 _ := (cancel_mono (embedding p)).mp (by
    rw [Category.assoc,r,i,Category.id_comp])
  have s : d ≫ a = 𝟙 _ := by
    apply c.1
    funext j
    apply inj
    change (unitAt p j ≫ d ≫ a) ≫ f = (unitAt p j ≫ 𝟙 _) ≫ f
    rw [Category.assoc (unitAt p j) (d ≫ a),Category.assoc d,i,r,Category.comp_id]
  exact ⟨⟨a,d,t,s⟩,i⟩

theorem point_range (hp : 2 ≤ p) (v : integral p ⟶ Adic p) :
    (∃ u, embedding p ≫ u = v) ↔
      ∃ x : Points (integral p), ∀ i, x ≫ item _ i = unitAt p i ≫ v := by
  rw [← delta_zero (embedding_mono hp),extension_kernel hp,pointQuot_zero hp]
  have e : weights hp v = fun i => unitAt p i ≫ v := by
    funext i
    change observe _ (onGenerators hp v) i = _
    rw [observe_apply,onGenerators_apply,← Category.assoc]
  rw [e]
  rfl

theorem point_inj (hp : 2 ≤ p) :
    Function.Injective (fun u : series p ⟶ Adic p => embedding p ≫ u) := by
  intro u v h
  have hz : embedding p ≫ (u-v) = 0 := by rw [Preadditive.comp_sub,sub_eq_zero]; exact h
  have hs : cokernel.desc _ _ hz = 0 := (corona_hom hp).elim _ _
  apply sub_eq_zero.mp
  rw [← cokernel.π_desc _ _ hz,hs,comp_zero]

end CondensedApex.Corona
