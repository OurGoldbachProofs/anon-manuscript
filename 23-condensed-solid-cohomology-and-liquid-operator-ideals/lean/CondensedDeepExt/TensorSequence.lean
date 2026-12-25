import CondensedDeepExt.TensorRows

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)


abbrev sequences : A ⥤ A := Functor.const (Discrete ℕ) ⋙ lim
def coord (Y : A) (i : ℕ) : sequences.obj Y ⟶ Y :=
  limit.π ((Functor.const (Discrete ℕ)).obj Y) ⟨i⟩
def assemble {X Y : A} (f : ℕ → (X ⟶ Y)) : X ⟶ sequences.obj Y :=
  limit.lift ((Functor.const (Discrete ℕ)).obj Y)
    { pt := X
      π :=
        { app := fun i => f i.as
          naturality := by
            rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
            simp } }
lemma assemble_coord {X Y : A} (f : ℕ → (X ⟶ Y)) (i : ℕ) :
    assemble f ≫ coord Y i = f i := by
  unfold assemble coord
  rw [limit.lift_π]

lemma coordinates (X Y : A) :
    Function.Bijective fun f : X ⟶ sequences.obj Y => fun i => f ≫ coord Y i := by
  constructor
  · intro f g h
    exact limit.hom_ext (fun i => congrFun h i.as)
  intro f
  exact ⟨assemble f,funext (assemble_coord f)⟩
lemma sequence_map {X Y : A} (f : X ⟶ Y) (i : ℕ) :
    sequences.map f ≫ coord Y i = coord X i ≫ f :=
  limMap_π ((Functor.const (Discrete ℕ)).map f) ⟨i⟩

variable {L B : A ⥤ A}
def stack (p : ℕ → (L ⟶ B)) : L ⟶ B ⋙ sequences where
  app X := assemble (fun i => (p i).app X)
  naturality X Y f := by
    apply (coordinates _ (B.obj Y)).1
    funext i
    change (L.map f ≫ _) ≫ _ = (_ ≫ sequences.map (B.map f)) ≫ _
    rw [Category.assoc,Category.assoc,assemble_coord,sequence_map,← Category.assoc,
      assemble_coord,(p i).naturality]

lemma stack_iff (p : ℕ → (L ⟶ B)) (X : A) :
    IsIso ((stack p).app X) ↔ ∀ T, Function.Bijective
      (fun u : T ⟶ L.obj X => fun i => u ≫ (p i).app X) := by
  rw [isIso_iff_yoneda_map_bijective]
  apply forall_congr'
  intro T
  have eq : (fun u : T ⟶ L.obj X => fun i => u ≫ (p i).app X) =
      (fun g : T ⟶ sequences.obj (B.obj X) => fun i => g ≫ coord _ i) ∘
        (fun u : T ⟶ L.obj X => u ≫ (stack p).app X) := by
    funext u i
    simp only [Function.comp_apply,stack,Category.assoc,assemble_coord]
  rw [eq,Function.Bijective.of_comp_iff' (coordinates T (B.obj X))]

lemma transfer [L.PreservesZeroMorphisms] [B.PreservesZeroMorphisms] (p : L ⟶ B)
    (S : ShortComplex A) (hl : (S.map L).Exact ∧ Epi (S.map L).g)
    (hb : (S.map B).Exact ∧ Epi (S.map B).g)
    [IsIso (p.app S.X₁)] [IsIso (p.app S.X₂)] : IsIso (p.app S.X₃) := by
  have := hl.2
  have := hb.2
  have eB : Epi (B.map S.g) := hb.2
  have eL : Epi (L.map S.g) := hl.2
  obtain ⟨l,hl'⟩ := hb.1.desc' (inv (p.app S.X₂) ≫ L.map S.g) (by
    change B.map S.f ≫ _ = _
    rw [← Category.assoc,← NatTrans.naturality_inv,Category.assoc,← L.map_comp,S.zero,
      L.map_zero,comp_zero])
  change B.map S.g ≫ l = _ at hl'
  refine ⟨l, (cancel_epi (L.map S.g)).mp ?_, (cancel_epi (B.map S.g)).mp ?_⟩
  · rw [← Category.assoc,p.naturality,Category.assoc,hl',IsIso.hom_inv_id_assoc,Category.comp_id]
  rw [← Category.assoc,hl',Category.assoc,p.naturality,IsIso.inv_hom_id_assoc,Category.comp_id]

lemma seq_exact (S : ShortComplex A) (h : S.Exact ∧ Epi S.g) :
    (S.map sequences).Exact ∧ Epi (S.map sequences).g := by
  have := h.2
  exact ⟨h.1.map sequences,inferInstanceAs (Epi (sequences.map S.g))⟩

end CondensedDeepExt.Solid
