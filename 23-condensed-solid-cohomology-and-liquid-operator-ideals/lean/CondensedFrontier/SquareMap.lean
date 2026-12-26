import CondensedFrontier.Bilinear
import CondensedFrontier.Stage

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

open Scale
variable {p : ℕ}

abbrev source (p : ℕ) := pairAt (series p) (series p)

def entry (p : ℕ) (i j : ℕ) : source p ⟶ pairAt (Adic p) (Adic p) :=
  actPair (coord (Adic p) i) (coord (Adic p) j)

def encode (hp : Nat.Prime p) : source p ⟶ series p :=
  assemble fun n => entry p n.unpair.1 n.unpair.2 ≫ (adic_pair hp).hom

lemma encode_proj (hp : Nat.Prime p) (i j : ℕ) :
    encode hp ≫ coord (Adic p) (Nat.pair i j) = entry p i j ≫ (adic_pair hp).hom := by
  rw [encode,assemble_coord,Nat.unpair_pair]

theorem encode_iso (hp : Nat.Prime p) : IsIso (encode hp) := by
  apply (isIso_iff_yoneda_map_bijective _).mpr
  intro V
  have he : Function.Bijective (fun f : V ⟶ source p => fun i j => f ≫ entry p i j) :=
    stage_reads hp.two_le V
  constructor
  · intro u v h
    apply he.1
    funext i j
    apply (cancel_mono (adic_pair hp).hom).mp
    change (u ≫ entry p i j) ≫ _ = (v ≫ entry p i j) ≫ _
    rw [Category.assoc,Category.assoc,← encode_proj,← Category.assoc,← Category.assoc v]
    exact congrArg (· ≫ coord _ _) h
  intro v
  obtain ⟨u,hu⟩ := he.2 (fun i j => v ≫ coord (Adic p) (Nat.pair i j) ≫ (adic_pair hp).inv)
  refine ⟨u,?_⟩
  apply Pi.hom_ext
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  have h : u ≫ entry p i j = v ≫ coord (Adic p) (Nat.pair i j) ≫ (adic_pair hp).inv :=
    congrFun (congrFun hu i) j
  change (u ≫ encode hp) ≫ coord _ _ = v ≫ coord _ _
  rw [Category.assoc,encode_proj,← Category.assoc,h,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
lemma actPair_scale {X V Y W : A} (f : X ⟶ Y) (g : V ⟶ W) (i j : ℕ) :
    actPair (i • f) (j • g) = (i*j) • actPair f g := by
  have hr (k : ℕ) : (k • fromHeart.map f) ▷ D₀ V = k • (fromHeart.map f ▷ D₀ V) :=
    (tensorRight (D₀ V)).map_nsmul
  have hl (k : ℕ) : D₀ Y ◁ (k • fromHeart.map g) = k • (D₀ Y ◁ fromHeart.map g) :=
    (tensorLeft (D₀ Y)).map_nsmul
  unfold actPair
  rw [fromHeart.map_nsmul,fromHeart.map_nsmul,MonoidalCategory.tensorHom_def,hr,hl,
    Preadditive.nsmul_comp,Preadditive.comp_nsmul,← mul_smul,total.map_nsmul,
    MonoidalCategory.tensorHom_def]

lemma actPair_comp {X Y V W L M : A} (f : X ⟶ Y) (g : V ⟶ W) (u : Y ⟶ L) (v : W ⟶ M) :
    actPair f g ≫ actPair u v = actPair (f ≫ u) (g ≫ v) := by
  unfold actPair
  rw [← total.map_comp,MonoidalCategory.tensorHom_comp_tensorHom,
    fromHeart.map_comp,fromHeart.map_comp]

lemma weighted_entry (p : ℕ) {a b : Weight × Weight} (f : a ⟶ b) (i j : ℕ) :
    actPair (step p a.1 b.1) (step p a.2 b.2) ≫ entry p i j =
    p ^ ((box a.1 a.2).val (Nat.pair i j) - (box b.1 b.2).val (Nat.pair i j)) • entry p i j := by
  rw [entry,actPair_comp,Scale.step,Scale.step,dilate_coord,dilate_coord,actPair_scale,box_val,box_val,
    ← pow_add]
  have h : b.1.val i ≤ a.1.val i := leOfHom f.1 i
  have k : b.2.val j ≤ a.2.val j := leOfHom f.2 j
  rw [show a.1.val i - b.1.val i + (a.2.val j - b.2.val j) =
    a.1.val i + a.2.val j - (b.1.val i + b.2.val j) by omega]

lemma encode_natural (hp : Nat.Prime p) {a b : Weight × Weight} (f : a ⟶ b) :
    actPair (step p a.1 b.1) (step p a.2 b.2) ≫ encode hp =
      encode hp ≫ step p (box a.1 a.2) (box b.1 b.2) := by
  apply Pi.hom_ext
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair _⟩
  change _ ≫ coord _ _ = _ ≫ coord _ _
  rw [Category.assoc,encode_proj,← Category.assoc,weighted_entry p f,
    Preadditive.nsmul_comp,Category.assoc (encode hp),Scale.step,
    dilate_coord,Preadditive.comp_nsmul,encode_proj]

def shapeIso (hp : Nat.Prime p) : tensorDiagram hp.two_le ≅ boxes ⋙ stages hp.two_le :=
  let e : source p ≅ series p := @asIso _ _ _ _ (encode hp) (encode_iso hp)
  NatIso.ofComponents (fun _ => e) (by
    intro a b f
    have e := tensor_map hp.two_le f
    exact (congrArg (· ≫ encode hp) e).trans (encode_natural hp f))

def square_zero (hp : Nat.Prime p) : pairAt (integral p) (integral p) ≅ integral p :=
  (tensorColimit hp).coconePointsIsoOfNatIso (gridUnion hp.two_le) (shapeIso hp)

end CondensedFrontier.Tensor
