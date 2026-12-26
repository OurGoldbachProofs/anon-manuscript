import CondensedApex.GridMono
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Grid
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor CondensedFrontier.Scale
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ}

abbrev axis (b : Bool) (n : ℕ) : ℕ :=
  if b then n.unpair.1 else n.unpair.2

def mask (p : ℕ) (b : Bool) : series p ⟶ series p :=
  assemble fun n => if decide (n.unpair.2 ≤ n.unpair.1) = b then coord (Adic p) n else 0

lemma partition (p : ℕ) : mask p true + mask p false = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord _ i = _ ≫ coord _ i
  rw [Preadditive.add_comp,mask,mask,assemble_coord,assemble_coord,Category.id_comp]
  cases decide (i.unpair.2 ≤ i.unpair.1) <;> simp

lemma triangular (hp : 2 ≤ p) (a : Weight) (b : Bool) :
    dilate p (a.val ∘ axis b) ≫ mask p b ≫ proj p = 0 := by
  let w : Weight := {
    val := fun n => a.val (max n.unpair.1 n.unpair.2)
    tail := by
      intro r
      obtain ⟨N,hN⟩ := a.tail r
      refine ⟨Nat.pair N N,fun n hn => hN _ ?_⟩
      obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
      rw [Nat.unpair_pair]
      by_contra! e
      exact hn.not_gt ((Nat.pair_lt_pair_left j (by omega : i < N)).trans
        (Nat.pair_lt_pair_right N (by omega))) }
  have h : dilate p (a.val ∘ axis b) ≫ mask p b = mask p b ≫ dilate p w.val := by
    apply Pi.hom_ext
    intro n
    change _ ≫ coord _ n = _ ≫ coord _ n
    rw [Category.assoc,Category.assoc,dilate_coord,Preadditive.comp_nsmul,mask,assemble_coord]
    split
    · next h =>
      rw [dilate_coord,Function.comp_apply]
      change p ^ a.val (axis b n) • _ = p ^ a.val (max _ _) • _
      subst b
      by_cases e : n.unpair.2 ≤ n.unpair.1
      · simp [axis,e]
      · simp [axis,e,max_eq_right (le_of_not_ge e)]
    · rw [comp_zero,smul_zero]
  rw [← Category.assoc,h,Category.assoc]
  exact (congrArg (mask p b ≫ ·) (weighted_range hp w)).trans comp_zero

lemma axes (hp : Nat.Prime p) (a b : ℕ → ℕ) :
    actPair (dilate p a) (dilate p b) ≫ encode hp =
      encode hp ≫ dilate p (fun n => a n.unpair.1 + b n.unpair.2) := by
  apply Pi.hom_ext
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  change _ ≫ coord _ _ = _ ≫ coord _ _
  rw [Category.assoc,encode_proj,← Category.assoc,entry,actPair_comp,dilate_coord,
    dilate_coord,actPair_scale,Preadditive.nsmul_comp,Category.assoc (encode hp),
    dilate_coord,Nat.unpair_pair,pow_add,Preadditive.comp_nsmul,encode_proj]
  rfl

lemma row_cut (hp : Nat.Prime p) :
    actPair (inc p) (𝟙 (series p)) ≫ encode hp ≫ mask p true ≫ proj p = 0 := by
  apply (alongRows hp).hom_ext
  intro a
  erw [comp_zero]
  change (bilinear.flip.obj (series p)).map (leg hp.two_le a) ≫ _ = 0
  have e : leg hp.two_le a ≫ inc p = dilate p a.val := leg_spec _ _
  rw [← act_left,← Category.assoc,actPair_comp,e,Category.id_comp,
    ← dilate_zero,← Category.assoc,axes,Category.assoc]
  simp only [add_zero]
  exact (congrArg (encode hp ≫ ·) (triangular hp.two_le a true)).trans comp_zero

lemma col_cut (hp : Nat.Prime p) :
    actPair (𝟙 (series p)) (inc p) ≫ encode hp ≫ mask p false ≫ proj p = 0 := by
  apply (alongCols hp).hom_ext
  intro a
  erw [comp_zero]
  change (bilinear.obj (series p)).map (leg hp.two_le a) ≫ _ = 0
  have e : leg hp.two_le a ≫ inc p = dilate p a.val := leg_spec _ _
  rw [← act_right,← Category.assoc,actPair_comp,e,Category.id_comp,
    ← dilate_zero,← Category.assoc,axes,Category.assoc]
  simp only [zero_add]
  exact (congrArg (encode hp ≫ ·) (triangular hp.two_le a false)).trans comp_zero

theorem intersection (hp : Nat.Prime p) {T : A}
    (u : T ⟶ pairAt (integral p) (series p)) (v : T ⟶ pairAt (series p) (integral p))
    (e : u ≫ actPair (inc p) (𝟙 _) = v ≫ actPair (𝟙 _) (inc p)) :
    (u ≫ actPair (inc p) (𝟙 _)) ≫ encode hp ≫ proj p = 0 := by
  have h : proj p = mask p true ≫ proj p + mask p false ≫ proj p := by
    rw [← Preadditive.add_comp,partition,Category.id_comp]
  rw [h,Preadditive.comp_add,Preadditive.comp_add,Category.assoc,row_cut,comp_zero,
    zero_add,e,Category.assoc,col_cut,comp_zero]

end CondensedApex.Grid
