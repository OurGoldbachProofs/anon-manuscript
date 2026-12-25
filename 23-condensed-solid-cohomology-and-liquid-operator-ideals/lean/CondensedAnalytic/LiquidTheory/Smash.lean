import CondensedAnalytic.LiquidTheory.FreeDescent

/-! Collapse the two axes of ℕ∞ × ℕ∞. The quotient has no continuous
section. We use finite closed descent, not point detection in a sheaf. -/
noncomputable section
open CategoryTheory Limits LiquidNullSequence Filter MonoidalCategory
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.Smash

abbrev Square := LiquidNullSequence.Seq ⊗ LiquidNullSequence.Seq

def row (i : ℕ) : LiquidNullSequence.Seq → LiquidNullSequence.Seq
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some j => OnePoint.some (Nat.pair i j)

lemma cont_row (i : ℕ) : Continuous (row i) := by
  rw [LightProfinite.continuous_iff_convergent]
  have h := (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id
  exact h.comp (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id)

def collapse : Square ⟶ LiquidNullSequence.Seq :=
  CompHausLike.ofHom _ ⟨seqFun row OnePoint.infty, by
    apply continuous_seqFun_infty row cont_row
    refine fun b => ⟨b, fun i hi t k hk => ?_⟩
    induction t using OnePoint.rec with
    | infty => exact ((OnePoint.infty_ne_coe k) hk).elim
    | coe j =>
      have he : Nat.pair i j = k := OnePoint.coe_injective hk
      exact he ▸ hi.trans (Nat.left_le_pair i j)⟩

lemma surj : Function.Surjective collapse := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact ⟨(OnePoint.infty, OnePoint.infty), rfl⟩
  | coe k =>
    refine ⟨(OnePoint.some (Nat.unpair k).1, OnePoint.some (Nat.unpair k).2), ?_⟩
    exact congrArg OnePoint.some (Nat.pair_unpair k)

lemma fiber_inf (x : Square) :
    collapse x = OnePoint.infty ↔ x.1 = OnePoint.infty ∨ x.2 = OnePoint.infty := by
  rcases x with ⟨i,j⟩
  induction i using OnePoint.rec with
  | infty => exact iff_of_true rfl (.inl rfl)
  | coe i =>
    induction j using OnePoint.rec with
    | infty => exact iff_of_true rfl (.inr rfl)
    | coe j =>
      exact iff_of_false (OnePoint.coe_ne_infty (Nat.pair i j))
        (not_or.mpr ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩)

lemma fiber_finite (x : Square) (k : ℕ) (h : collapse x = OnePoint.some k) :
    x = (OnePoint.some (Nat.unpair k).1, OnePoint.some (Nat.unpair k).2) := by
  rcases x with ⟨i,j⟩
  induction i using OnePoint.rec with
  | infty => exact ((OnePoint.infty_ne_coe k) h).elim
  | coe i =>
    induction j using OnePoint.rec with
    | infty => exact ((OnePoint.infty_ne_coe k) h).elim
    | coe j =>
      have he : Nat.pair i j = k := OnePoint.coe_injective h
      subst k
      rw [Nat.unpair_pair]

lemma fiber (x y : Square) (h : collapse x = collapse y) :
    x = y ∨ (collapse x = OnePoint.infty ∧ collapse y = OnePoint.infty) := by
  induction hx : collapse x using OnePoint.rec with
  | infty => exact .inr ⟨rfl,h.symm.trans hx⟩
  | coe k =>
    exact .inl ((fiber_finite x k hx).trans (fiber_finite y k (h.symm.trans hx)).symm)

def kill : LiquidNullSequence.Seq ⟶ LiquidNullSequence.Seq :=
  DerivedCondensed.Light.natUnionInftyToPt ≫ point OnePoint.infty

abbrev first : Square ⟶ Square := kill ▷ LiquidNullSequence.Seq
abbrev second : Square ⟶ Square := LiquidNullSequence.Seq ◁ kill

lemma collapse_first (x : Square) : collapse (first x) = OnePoint.infty := rfl

lemma collapse_second (x : Square) : collapse (second x) = OnePoint.infty :=
  (fiber_inf _).2 (.inr rfl)

variable {M : LightCondAb}

lemma vanishing (u : Fr Square ⟶ M) (hl : FrMap first ≫ u = 0)
    (hr : FrMap second ≫ u = 0) {X : LightProfinite.{0}} (a : X ⟶ Square)
    (ha : ∀ t, collapse (a t) = OnePoint.infty) : FrMap a ≫ u = 0 := by
  apply free_closed_cover {t | (a t).1 = OnePoint.infty} {t | (a t).2 = OnePoint.infty}
    (isClosed_eq (continuous_fst.comp (ConcreteCategory.hom a).continuous) continuous_const)
    (isClosed_eq (continuous_snd.comp (ConcreteCategory.hom a).continuous) continuous_const)
    (fun t => (fiber_inf _).mp (ha t))
  · intro Z i hi
    have eq : (i ≫ a) ≫ first = i ≫ a := by
      apply ConcreteCategory.hom_ext
      intro t
      exact Prod.ext (hi t).symm rfl
    unfold FrMap at hl ⊢
    rw [comp_zero, ← Category.assoc, ← Functor.map_comp, ← eq,
      Functor.map_comp, Category.assoc, hl, comp_zero]
  · intro Z i hi
    have eq : (i ≫ a) ≫ second = i ≫ a := by
      apply ConcreteCategory.hom_ext
      intro t
      exact Prod.ext rfl (hi t).symm
    unfold FrMap at hr ⊢
    rw [comp_zero, ← Category.assoc, ← Functor.map_comp, ← eq,
      Functor.map_comp, Category.assoc, hr, comp_zero]

theorem descend (u : Fr Square ⟶ M) (hl : FrMap first ≫ u = 0)
    (hr : FrMap second ≫ u = 0) :
    ∃! v : Fr LiquidNullSequence.Seq ⟶ M, FrMap collapse ≫ v = u := by
  apply free_descend collapse surj
  intro Z a b h
  have he (t : Z) : collapse (a t) = collapse (b t) :=
    congrArg (fun g : Z ⟶ LiquidNullSequence.Seq => g t) h
  apply free_closed_cover {t | a t = b t} {t | collapse (a t) = OnePoint.infty}
    (isClosed_eq (ConcreteCategory.hom a).continuous (ConcreteCategory.hom b).continuous)
    (isClosed_eq ((ConcreteCategory.hom collapse).continuous.comp
      (ConcreteCategory.hom a).continuous) continuous_const)
    (fun t => (fiber _ _ (he t)).imp_right And.left)
  · intro X i hi
    have eq : i ≫ a = i ≫ b := ConcreteCategory.hom_ext _ _ hi
    unfold FrMap
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, eq]
  · intro X i hi
    have ha := vanishing u hl hr (i ≫ a) hi
    have hb := vanishing u hl hr (i ≫ b) (fun t => (he (i t)).symm.trans (hi t))
    unfold FrMap at ha hb ⊢
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ha, hb]

end CondensedAnalytic.LiquidTheory.Smash
