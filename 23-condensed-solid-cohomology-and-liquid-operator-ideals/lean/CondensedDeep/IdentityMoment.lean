import CondensedDeep.IdentityRank
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Compare all endomorphism moments with orbit counts by shifting along
the identity, then applying Burnside's lemma. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section

namespace CondensedDeep.Grass
open Module Finset
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V]
  [Module (ZMod q) V]

def Stable (A : Module.End (ZMod q) V) (W : Submodule (ZMod q) V) : Prop :=
  ∀ x : V, x ∈ W → A x ∈ W

lemma stable_sub (A : Module.End (ZMod q) V) (c : ZMod q) (W : Submodule (ZMod q) V) :
    Stable (A-c • 1) W ↔ Stable A W := by
  constructor
  · intro h x hx
    have he := W.add_mem (h x hx) (W.smul_mem c hx)
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
      sub_add_cancel] using he
  intro h x hx
  simpa only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self] using
    W.sub_mem (h x hx) (W.smul_mem c hx)

@[instance_reducible] def tupleAction (m : ℕ) :
    MulAction (V ≃ₗ[ZMod q] V) (Fin m → Submodule (ZMod q) V) where
  smul g X := fun i => (X i).map g.toLinearMap
  one_smul X := funext fun i => Submodule.map_id (X i)
  mul_smul f g X := funext fun i => Submodule.map_comp g.toLinearMap f.toLinearMap (X i)

attribute [local instance] tupleAction

def configurationCount (q : ℕ) [Fact q.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod q) V] (m : ℕ) :=
  Nat.card (Quotient (MulAction.orbitRel (V ≃ₗ[ZMod q] V) (Fin m → Submodule (ZMod q) V)))

variable [Fintype V]

def invariantSpaces (r : ℕ) (A : Module.End (ZMod q) V) : Finset (Submodule (ZMod q) V) :=
  univ.filter fun W => finrank (ZMod q) W = r ∧ Stable A W

lemma invariantSpaces_sub (r : ℕ) (A : Module.End (ZMod q) V) (c : ZMod q) :
    invariantSpaces r (A-c • 1) = invariantSpaces r A := by
  ext
  simp only [invariantSpaces,mem_filter,stable_sub]

lemma good_shifts (hq : 2*finrank (ZMod q) V ≤ q) (A : Module.End (ZMod q) V) :
    q ≤ 2 * (univ.filter fun c : ZMod q => Function.Injective ⇑(A-c • 1)).card := by
  let P (c : ZMod q) := Function.Injective ⇑(A-c • 1)
  have hs : (univ.filter fun c => ¬ P c) ⊆ A.charpoly.roots.toFinset := by
    intro c hc
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr ?_)
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly A c).mp
    rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def,Ne,LinearMap.ker_eq_bot]
    exact (mem_filter.mp hc).2
  have hc := (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans_eq A.charpoly_natDegree))
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,ZMod.card] at he
  change q ≤ 2 * (univ.filter P).card
  omega

lemma fixed_count (g : V ≃ₗ[ZMod q] V) (r m : ℕ) :
    (invariantSpaces r g.toLinearMap).card^m ≤
      Fintype.card (MulAction.fixedBy (Fin m → Submodule (ZMod q) V) g) := by
  let S := invariantSpaces r g.toLinearMap
  have h (W : S) : W.val.map g.toLinearMap = W.val := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.map_le_iff_le_comap.mpr ?_)
      (Submodule.equivMapOfInjective g.toLinearMap g.injective W.val).finrank_eq.le
    exact fun _ hx => (mem_filter.mp W.property).2.2 _ hx
  let f (X : Fin m → S) : MulAction.fixedBy (Fin m → Submodule (ZMod q) V) g :=
    ⟨fun i => (X i).val, MulAction.mem_fixedBy.mpr (funext fun i => h (X i))⟩
  have hi : Function.Injective f := by
    intro X Y e
    exact funext (fun i => Subtype.ext (congrFun (congrArg Subtype.val e) i))
  have he := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at he
  exact he

variable [Fintype (Module.End (ZMod q) V)]

lemma end_to_gl (hq : 2*finrank (ZMod q) V ≤ q)
    (F : Module.End (ZMod q) V → ℕ)
    (hf : ∀ A (c : ZMod q), F (A-c • 1) = F A) :
    ∑ A, F A ≤ 2 * ∑ A ∈ univ.filter (fun B : Module.End (ZMod q) V => Function.Injective ⇑B), F A := by
  let G (A : Module.End (ZMod q) V) := if Function.Injective ⇑A then F A else 0
  have h (A : Module.End (ZMod q) V) :
      q * F A ≤ 2 * ∑ c : ZMod q, G (A-c • 1) := by
    simp only [G,hf,← sum_filter,sum_const,smul_eq_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (good_shifts hq A)
  have hr := sum_le_sum (s := univ) (fun A _ => h A)
  have he (c : ZMod q) : ∑ A, G (A-c • 1) = ∑ A, G A :=
    (Equiv.subRight (c • (1 : Module.End (ZMod q) V))).sum_comp G
  rw [← mul_sum,← mul_sum,sum_comm] at hr
  simp only [he,sum_const,card_univ,ZMod.card,smul_eq_mul] at hr
  rw [mul_left_comm 2] at hr
  rw [sum_filter]
  exact Nat.le_of_mul_le_mul_left hr (Fact.out : q.Prime).pos

theorem subspace_moment (hq : 2*finrank (ZMod q) V ≤ q) (r m : ℕ) :
    ∑ A : Module.End (ZMod q) V, (invariantSpaces r A).card^m ≤
      2 * configurationCount q V m * q^(finrank (ZMod q) V * finrank (ZMod q) V) := by
  let G := V ≃ₗ[ZMod q] V
  let hfin : Finite G := Finite.of_injective (fun g : G => g.toLinearMap)
    LinearEquiv.toLinearMap_injective
  let _ : Fintype G := Fintype.ofFinite G
  let F (A : Module.End (ZMod q) V) := (invariantSpaces r A).card^m
  have hs : ∑ A ∈ univ.filter (fun B : Module.End (ZMod q) V => Function.Injective ⇑B), F A = ∑ g : G, F g.toLinearMap := by
    symm
    apply sum_bij (fun g _ => g.toLinearMap)
    · exact fun g _ => mem_filter.mpr ⟨mem_univ _,g.injective⟩
    · exact fun _ _ _ _ e => LinearEquiv.toLinearMap_injective e
    · exact fun A h => ⟨LinearEquiv.ofInjectiveEndo A (mem_filter.mp h).2,mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  have hb : ∑ g : G, F g.toLinearMap ≤ configurationCount q V m * Fintype.card G := by
    refine (sum_le_sum (s := univ) fun g _ => fixed_count g r m).trans_eq ?_
    rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,configurationCount,
      Nat.card_eq_fintype_card]
  have hc : Fintype.card G ≤ q^(finrank (ZMod q) V * finrank (ZMod q) V) := by
    have h := Fintype.card_le_of_injective (fun g : G => g.toLinearMap)
      LinearEquiv.toLinearMap_injective
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := V →ₗ[ZMod q] V),ZMod.card,Module.finrank_linearMap] at h
    exact h
  refine (end_to_gl hq F (fun A c => by simp only [F,invariantSpaces_sub])).trans ?_
  rw [hs,mul_assoc 2]
  exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hc))

end CondensedDeep.Grass
