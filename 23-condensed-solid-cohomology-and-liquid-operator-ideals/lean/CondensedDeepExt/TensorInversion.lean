import CondensedDeepExt.TensorAction
import CondensedDeepExt.CrtLocal
import CondensedDeepExt.HomTelescope

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)

abbrev integerCofan : Cofan (fun _ : ℕ => disc ℤ) := Cofan.mk integerSum summand

def integerColimit : IsColimit integerCofan := by
  refine Cofan.IsColimit.mk _ (fun s => (sumHom s.pt).symm s.inj) ?_ ?_
  · intro s i
    change summand i ≫ _ = _
    rw [← sumHom_apply, AddEquiv.apply_symm_apply]
  · intro s f hf
    apply (sumHom s.pt).injective
    rw [AddEquiv.apply_symm_apply]
    funext i
    rw [sumHom_apply]
    exact hf i

section General

variable {C : Type*} [Category* C] [Preadditive C] (F : A ⥤ C)
  [PreservesColimitsOfShape (Discrete ℕ) F]

omit [Preadditive C] in
lemma sum_coordinates (Y : C) :
    Function.Bijective (fun f : F.obj integerSum ⟶ Y => fun i => F.map (summand i) ≫ f) := by
  let t := isColimitCofanMkObjOfIsColimit F (fun _ : ℕ => disc ℤ) summand integerColimit
  refine ⟨fun f g e => Cofan.IsColimit.hom_ext t _ _ (congrFun e), fun x => ?_⟩
  exact ⟨Cofan.IsColimit.desc t x, funext (Cofan.IsColimit.fac t x)⟩

variable [F.Additive] {w : ℕ → ℕ} {d : integerSum ⟶ integerSum}
  (hd : ∀ i, summand i ≫ d = summand i - w i • summand (i+1))
  (hw : ∀ i, IsIso (w i • 𝟙 (F.obj (disc ℤ))))

include hd hw in
lemma triangular_solve {Y : C} (a : F.obj (disc ℤ) ⟶ Y) (b : F.obj integerSum ⟶ Y) :
    ∃! v, F.map (summand 0) ≫ v = a ∧ F.map d ≫ v = b := by
  let u := fun i => w i • 𝟙 (F.obj (disc ℤ))
  have hu (i : ℕ) : IsIso (u i) := hw i
  let z : ℕ → (F.obj (disc ℤ) ⟶ Y) := Nat.rec a
    (fun i x => inv (u i) ≫ (x - F.map (summand i) ≫ b))
  obtain ⟨v,hv⟩ := (sum_coordinates F Y).surjective z
  have h (x : F.obj integerSum ⟶ Y) (i : ℕ) :
      F.map (summand i) ≫ F.map d ≫ x =
         F.map (summand i) ≫ x - u i ≫ F.map (summand (i+1)) ≫ x := by
    unfold u
    rw [← Category.assoc, ← F.map_comp, hd, F.map_sub, F.map_nsmul,
      Preadditive.sub_comp, Preadditive.nsmul_comp, Preadditive.nsmul_comp, Category.id_comp]
  have hv' (i : ℕ) : F.map (summand i) ≫ v = z i := congrFun hv i
  have hb : F.map d ≫ v = b := by
    apply (sum_coordinates F Y).injective
    funext i
    change F.map (summand i) ≫ F.map d ≫ v = _
    rw [h, hv', hv', show z (i+1) = inv (u i) ≫ (z i - F.map (summand i) ≫ b) from rfl,
      IsIso.hom_inv_id_assoc, sub_sub_cancel]
  refine ⟨v, ⟨hv' 0, hb⟩, ?_⟩
  rintro x ⟨h₀, hx⟩
  apply (sum_coordinates F Y).injective
  funext i
  change F.map (summand i) ≫ x = F.map (summand i) ≫ v
  induction i with
  | zero => exact h₀.trans (hv' 0).symm
  | succ i ih =>
    have e : F.map (summand i) ≫ F.map d ≫ x = F.map (summand i) ≫ F.map d ≫ v := by
      rw [hx,hb]
    rw [h,h,ih] at e
    exact (cancel_epi (u i)).mp (sub_right_inj.mp e)

include hd hw in
lemma telescope_mono : Mono (F.map d) := by
  obtain ⟨v,⟨_,hv⟩,_⟩ := triangular_solve F hd hw 0 (𝟙 _)
  exact mono_of_mono_fac hv

include hd hw in
lemma telescope_isIso {Y : A} {g : integerSum ⟶ Y} (hz : d ≫ g = 0)
    [Epi (F.map g)]
    (he : ∀ x : F.obj integerSum ⟶ F.obj (disc ℤ), F.map d ≫ x = 0 →
      ∃ u, x = F.map g ≫ u) :
    IsIso (F.map (summand 0 ≫ g)) := by
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := triangular_solve F hd hw (𝟙 _) 0
  obtain ⟨u,hu⟩ := he x hx'
  rw [F.map_comp]
  have hr : (F.map (summand 0) ≫ F.map g) ≫ u = 𝟙 _ := by rw [Category.assoc, ← hu, hx]
  refine ⟨u, hr, (cancel_epi (F.map g)).mp ?_⟩
  rw [← Category.assoc, ← hu, Category.comp_id]
  obtain ⟨v,_,hv⟩ := triangular_solve F hd hw (F.map (summand 0) ≫ F.map g) 0
  apply Eq.trans (b := v)
  · exact hv _ ⟨by rw [← Category.assoc,hx,Category.id_comp],
      by rw [← Category.assoc, hx', zero_comp]⟩
  exact (hv _ ⟨rfl, by rw [← F.map_comp,hz,F.map_zero]⟩).symm

end General

variable [HasDerivedCategory LightCondAb]

lemma telescope_derived {Y : A} {w : ℕ → ℕ} {d : integerSum ⟶ integerSum}
    {g : integerSum ⟶ Y} {hz : d ≫ g = 0}
    (hs : (ShortComplex.mk d g hz).ShortExact)
    (hd : ∀ i, summand i ≫ d = summand i - w i • summand (i+1))
    (F : D ⥤ DSolid) [F.CommShift ℤ] [F.IsTriangulated] [F.Additive]
    [PreservesColimitsOfShape (Discrete ℕ) F]
    (hw : ∀ i, IsIso (w i • 𝟙 (F.obj ((singleFunctor A 0).obj (disc ℤ))))) :
    IsIso (F.map ((singleFunctor A 0).map (summand 0 ≫ g))) := by
  have := single_sums ℕ 0
  let G := singleFunctor A 0 ⋙ F
  let T := F.mapTriangle.obj hs.singleTriangle
  have ht : T ∈ distinguishedTriangles := F.map_distinguished _ hs.singleTriangle_distinguished
  have hm : Mono T.mor₁ := telescope_mono G hd hw
  have he : Epi (G.map g) := T.epi₂ ht (T.mor₃_eq_zero_of_mono₁ ht hm)
  exact telescope_isIso G hd hw hz (fun x hx => T.yoneda_exact₂ ht x hx)

theorem telescope_tensor {Y : A} {w : ℕ → ℕ} {d : integerSum ⟶ integerSum}
    {g : integerSum ⟶ Y} {hz : d ≫ g = 0}
    (hs : (ShortComplex.mk d g hz).ShortExact)
    (hd : ∀ i, summand i ≫ d = summand i - w i • summand (i+1))
    (X : DSolid) (hw : ∀ i, IsIso (w i • 𝟙 X)) :
    IsIso (X ◁ fromHeart.map (summand 0 ≫ g)) := by
  let _ := (solidLeft X).shift
  have := (solidLeft X).triangulated
  have : Lsolid.IsLeftAdjoint := ⟨_,⟨derivedReflection⟩⟩
  have : (tensorLeft X).IsLeftAdjoint := ⟨_,⟨solidAdjunction X⟩⟩
  apply telescope_derived hs hd (Lsolid ⋙ tensorLeft X)
  intro i
  let R := tensorRight (D₀ (disc ℤ))
  let _ := (solidRight (D₀ (disc ℤ))).shift
  have := (solidRight (D₀ (disc ℤ))).triangulated
  have : IsIso (w i • 𝟙 X) := hw i
  change IsIso (w i • 𝟙 (R.obj X))
  rw [← R.map_id, ← R.map_nsmul]
  infer_instance

theorem rational_tensor_invert (X : DSolid)
    (h : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 X)) :
    IsIso (X ◁ fromHeart.map adeleUnit) := by
  have hr := telescope_tensor rational_sequence summand_relation X
    (fun i => h _ (factorial_ne i))
  rw [summand_zero_rational] at hr
  rw [adeleUnit, fromHeart.map_comp, whiskerLeft_comp]
  infer_instance

end CondensedDeepExt.Solid
