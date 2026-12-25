import CondensedDeepExt.OrdinalDiagrams
import CondensedDeepExt.OrdinalCocycle
import Mathlib.CategoryTheory.Category.Preorder

/-!
Surjective transitions on ω₁ need not imply vanishing of the first right
derived inverse limit. The group here is Mathlib's derived functor of lim
on the full diagram category, in addition to the concrete Roos quotient.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace CondensedDeepExt.OrdinalTower

abbrev Diagrams := Stageᵒᵖ ⥤ AddCommGrpCat.{1}
abbrev Integers := ULift.{1} ℤ

def finiteSupport : Diagrams where
  obj a := AddCommGrpCat.of (A a.unop)
  map f := AddCommGrpCat.ofHom (res (leOfHom f.unop))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact res_self x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (res_trans (leOfHom g.unop) (leOfHom f.unop) x).symm

theorem surjective_maps {a b : Stageᵒᵖ} (f : a ⟶ b) :
    Function.Surjective (finiteSupport.map f) := res_surjective (leOfHom f.unop)

def twist {a b : Stage} (h : a ≤ b) : A b × Integers →+ A a × Integers where
  toFun t := (res h t.1 + t.2.down • diff h, t.2)
  map_zero' := by
    change (res h 0 + (0 : ℤ) • diff h, (0 : Integers)) = _
    simp
  map_add' x y := by
    refine Prod.ext ?_ rfl
    change res h (x.1 + y.1) + (x.2.down + y.2.down) • diff h =
      res h x.1 + x.2.down • diff h + (res h y.1 + y.2.down • diff h)
    rw [map_add, add_smul, add_add_add_comm]

lemma twist_self (a : Stage) (x : A a × Integers) : twist le_rfl x = x := by
  refine Prod.ext ?_ rfl
  change res le_rfl x.1 + x.2.down • diff (le_refl a) = x.1
  rw [res_self, diff_self, smul_zero, add_zero]

lemma twist_trans {a b c : Stage} (h : a ≤ b) (k : b ≤ c) (x : A c × Integers) :
    twist h (twist k x) = twist (h.trans k) x := by
  refine Prod.ext ?_ rfl
  change res h (res k x.1 + x.2.down • diff k) + x.2.down • diff h =
    res (h.trans k) x.1 + x.2.down • diff (h.trans k)
  rw [map_add, res_trans, map_zsmul, ← diff_trans h k, smul_add, add_assoc,
    add_comm (x.2.down • res h (diff k))]

def extension : Diagrams where
  obj a := AddCommGrpCat.of (A a.unop × Integers)
  map f := AddCommGrpCat.ofHom (twist (leOfHom f.unop))
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact twist_self a.unop x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (twist_trans (leOfHom g.unop) (leOfHom f.unop) x).symm

def constantZ : Diagrams := (Functor.const _).obj (AddCommGrpCat.of Integers)

def inclusion : finiteSupport ⟶ extension where
  app a := AddCommGrpCat.ofHom (AddMonoidHom.inl (A a.unop) Integers)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro x
    let h := leOfHom f.unop
    change (res h x, (0 : Integers)) = (res h x + (0 : ℤ) • diff h, 0)
    rw [zero_smul, add_zero]

def projection : extension ⟶ constantZ where
  app a := AddCommGrpCat.ofHom (AddMonoidHom.snd (A a.unop) Integers)
  naturality _ _ _ := by ext; rfl

def sequence : ShortComplex Diagrams := ShortComplex.mk inclusion projection (by ext; rfl)

lemma exact_sequence : sequence.ShortExact where
  exact := by
    apply diagram_exact
    intro j
    rw [ShortComplex.ab_exact_iff]
    rintro ⟨x, n⟩ (h : n = 0)
    subst n
    exact ⟨x, rfl⟩
  mono_f := by
    have h (a : Stageᵒᵖ) : Mono (inclusion.app a) := by
      rw [AddCommGrpCat.mono_iff_injective]
      exact fun _ _ he => congrArg (Prod.fst : A a.unop × Integers → A a.unop) he
    exact NatTrans.mono_of_mono_app inclusion
  epi_g := by
    have h (a : Stageᵒᵖ) : Epi (projection.app a) := by
      rw [AddCommGrpCat.epi_iff_surjective]
      exact fun n => ⟨(0, n), rfl⟩
    exact NatTrans.epi_of_epi_app projection

theorem nonsplit : ¬ Nonempty sequence.Splitting := by
  rintro ⟨s⟩
  let t : constantZ ⟶ extension := s.s
  let v (a : Stage) : A a × Integers := t.app (op a) (1 : Integers)
  have hv (a : Stage) : (v a).2 = 1 := by
    have h : t.app (op a) ≫ projection.app (op a) = 𝟙 (constantZ.obj (op a)) :=
      NatTrans.congr_app s.s_g (op a)
    exact ConcreteCategory.congr_hom h (1 : Integers)
  refine no_section (fun a => (v a).1) (fun a b h => ?_)
  have hc : v a = twist h (v b) :=
    ConcreteCategory.congr_hom (t.naturality (homOfLE h).op) (1 : Integers)
  change (v a).1 = _
  rw [hc]
  change res h (v b).1 + (v b).2.down • diff h = _
  rw [hv]
  exact congrArg (res h (v b).1 + ·) (one_smul ℤ (diff h))

attribute [local instance] diagram_additive diagram_injectives integers_projective

theorem derived_limit_ne_zero :
    ¬ IsZero (((lim : Diagrams ⥤ AddCommGrpCat.{1}).rightDerived 1).obj finiteSupport) := by
  intro hz
  exact nonsplit (splitting_of_zero constLimAdj (P := AddCommGrpCat.of Integers)
    exact_sequence (Iso.refl _) hz)

theorem surjective_counterexample :
    (∀ ⦃a b : Stageᵒᵖ⦄ (f : a ⟶ b), Function.Surjective (finiteSupport.map f)) ∧
    Nontrivial (((lim : Diagrams ⥤ AddCommGrpCat.{1}).rightDerived 1).obj finiteSupport) := by
  refine ⟨fun _ _ f => surjective_maps f, ?_⟩
  by_contra! hs
  apply derived_limit_ne_zero
  rw [IsZero.iff_id_eq_zero]
  ext
  exact Subsingleton.elim _ _

end CondensedDeepExt.OrdinalTower
