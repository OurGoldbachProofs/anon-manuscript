import CondensedDeep.IdentityGrass
import CondensedDeep.IdentityRatio

/-! Incidence interchange between a lower and an upper interval. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace CondensedDeep.Grass
open Module Finset Submodule Newton
open scoped Classical

variable {q k l t n : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V]

def move (e : V ≃ₗ[ZMod q] V) (l : ℕ) : Spaces q V l ≃ Spaces q V l :=
  (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun U =>
    ((e.submoduleMap U).finrank_eq.congr_left)

section
variable [Fintype V]

lemma upper_constant (S T : Spaces q V t) (l : ℕ) :
    (∑ U : Spaces q V l, if S.val ≤ U.val then (1:ℝ) else 0) =
    (∑ U : Spaces q V l, if T.val ≤ U.val then (1:ℝ) else 0) := by
  let f := LinearEquiv.ofFinrankEq (R := ZMod q) S.val T.val
    (S.property.trans T.property.symm)
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have hm : S.val.map e.toLinearMap = T.val := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.map_le_iff_le_comap.mpr
      intro x hx
      rw [mem_comap,LinearEquiv.coe_toLinearMap,← he ⟨x,hx⟩]
      exact (f ⟨x,hx⟩).property
    exact (T.property.trans (S.property.symm.trans (e.submoduleMap S.val).finrank_eq)).le
  apply Fintype.sum_equiv (move e l)
  intro U
  have hh : T.val ≤ (move e l U).val ↔ S.val ≤ U.val := by
    change T.val ≤ U.val.map e.toLinearMap ↔ _
    rw [← hm]
    exact Submodule.map_le_map_iff_of_injective e.injective _ _
  simp only [hh]

lemma upper_sum (hq : 3 ≤ q) (hV : finrank (ZMod q) V = n) (S : Spaces q V t)
    (l : ℕ) :
    (∑ U : Spaces q V l, if S.val ≤ U.val then (1:ℝ) else 0) =
      Fintype.card (Spaces q V l) * flag q n t l := by
  have ht : t ≤ n := S.property.symm.trans_le (S.val.finrank_le.trans_eq hV)
  apply mul_left_cancel₀ (spaces_pos hq hV ht).ne'
  calc
    _ = ∑ T : Spaces q V t, ∑ U : Spaces q V l, if T.val ≤ U.val then (1:ℝ) else 0 := by
      simp_rw [fun T : Spaces q V t => upper_constant T S l]
      rw [sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [fun U : Spaces q V l => lower_sum hq U.val U.property hV ht]
      rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

end

def entryMap (A : Module.End (ZMod q) V) (U : Submodule (ZMod q) V) :=
  U.mkQ.comp (A.domRestrict U)

lemma ker_inter (A : Module.End (ZMod q) V) (U : Submodule (ZMod q) V) :
    finrank (ZMod q) (U ⊓ U.comap A : Submodule (ZMod q) V) =
      finrank (ZMod q) (entryMap A U).ker := by
  have hm : (entryMap A U).ker.map U.subtype = U ⊓ U.comap A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z.property, (Submodule.Quotient.mk_eq_zero U).mp ?_⟩
      exact LinearMap.mem_ker.mp hz
    intro hx
    exact ⟨⟨x,hx.1⟩,LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero U).mpr hx.2),rfl⟩
  rw [← hm]
  exact (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq.symm

lemma dim_sup [Fintype V] (A : Module.End (ZMod q) V) (W : Spaces q V k) :
    finrank (ZMod q) (W.val ⊔ W.val.map A : Submodule (ZMod q) V) =
      k + (k - finrank (ZMod q) (entryMap A W.val).ker) := by
  have h := (entryMap A W.val).finrank_range_add_finrank_ker
  unfold entryMap at h
  rw [LinearMap.range_comp,LinearMap.range_domRestrict,W.property] at h
  let B := W.val.map A
  let f := W.val.mkQ.domRestrict B
  have hm : f.ker.map B.subtype = W.val ⊓ B := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(Submodule.Quotient.mk_eq_zero W.val).mp (LinearMap.mem_ker.mp hz),z.property⟩
    intro hx
    exact ⟨⟨x,hx.2⟩,LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero W.val).mpr hx.1),rfl⟩
  have hg := f.finrank_range_add_finrank_ker
  rw [(Submodule.equivMapOfInjective B.subtype B.subtype_injective f.ker).finrank_eq,hm] at hg
  unfold f B at hg
  rw [LinearMap.range_domRestrict] at hg
  have hf := Submodule.finrank_sup_add_finrank_inf_eq W.val (W.val.map A)
  rw [W.property] at hf
  unfold entryMap
  omega

lemma relation (A : Module.End (ZMod q) V) (U W : Submodule (ZMod q) V) :
    W ≤ U ⊓ U.comap A ↔ W ⊔ W.map A ≤ U := by
  rw [le_inf_iff,sup_le_iff,Submodule.map_le_iff_le_comap]

lemma incidence_equation [Fintype V] (hq : 3 ≤ q) (hV : finrank (ZMod q) V = n)
    (hk : k ≤ n) (l : ℕ) (A : Module.End (ZMod q) V) :
    (Fintype.card (Spaces q V k) : ℝ) * ∑ U : Spaces q V l,
        flag q n k (finrank (ZMod q) (entryMap A U.val).ker) =
      Fintype.card (Spaces q V l) * ∑ W : Spaces q V k,
        flag q n (k+(k-finrank (ZMod q) (entryMap A W.val).ker)) l := by
  rw [mul_sum,mul_sum]
  calc
    _ = ∑ U : Spaces q V l, ∑ W : Spaces q V k,
        if W.val ⊔ W.val.map A ≤ U.val then (1:ℝ) else 0 := by
      refine sum_congr rfl fun U _ => ?_
      rw [← lower_sum hq _ (ker_inter A U.val) hV hk]
      simp_rw [relation]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun W _ => ?_
      exact upper_sum hq hV ⟨_,dim_sup A W⟩ l

end CondensedDeep.Grass
