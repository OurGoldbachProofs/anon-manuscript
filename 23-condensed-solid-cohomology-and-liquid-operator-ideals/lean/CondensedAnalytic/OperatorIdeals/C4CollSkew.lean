import CondensedAnalytic.OperatorIdeals.C3Collision

/-! Nine-dimensional skew maps and upper bounds for the exceptional strata. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Further
open Module Finset CondensedAnalytic.OperatorIdeals.Geometry
open scoped Classical
variable {p r : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  {B : LinearMap.BilinForm (ZMod p) E}

lemma pair_count (hr : r ≤ 9) : Nat.card (Pairs r) = r.choose 2 := by
  rw [Nat.card_eq_fintype_card]
  interval_cases r <;> decide

variable [Fintype E]

lemma family_card (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9) :
    p^36 ≤ Nat.card (family B) := by
  let b := finBasisOfFinrankEq _ _ hd
  have hh : Function.Injective (write b hb) := by
    intro f g he
    ext z
    rw [← read_write b hb f,← read_write b hb g,he]
  have ht := Nat.card_le_card_of_injective _ hh
  rw [Nat.card_fun,pair_count le_rfl,show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at ht
  exact ht

lemma extension_bound (hp : 3 ≤ p) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (W : Submodule (ZMod p) E) (c : ZMod p) :
    Nat.card {A : family B // ∀ x ∈ W, A.val x = c • x} ≤ p ^ ((9-finrank (ZMod p) W).choose 2) := by
  obtain ⟨V,hv⟩ := W.exists_isCompl
  have he := Submodule.finrank_add_eq_of_isCompl hv
  have hr : finrank (ZMod p) V = 9 - finrank (ZMod p) W := by omega
  let b := finBasisOfFinrankEq _ _ hr
  let f (A : {A : family B // ∀ x ∈ W, A.val x = c • x}) (z : Pairs (9-finrank (ZMod p) W)) :=
    B (A.val.val (b z.val.1)) (b z.val.2)
  have hi : Function.Injective f := by
    intro A D h
    exact Subtype.ext (extension_inj hp hb hv b _ _ (fun x hx =>
      (A.property x hx).trans (D.property x hx).symm) (congrFun h))
  have ht := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fun,pair_count (Nat.sub_le _ _),show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at ht
  exact ht

def degree (j : ℕ) := if j = 4 then 15 else 33-3*j

lemma quota {p j : ℕ} (hj : j ≤ 4) (hp : 1 ≤ p) :
    2*p^((j+3)*(9-(j+3))) * p^((9-(j+3)).choose 2) +
      8*p^(8*(j+2)-1-(j+2)^2)*p * p^((9-(j+2)).choose 2)
       ≤ 10*p^(degree j) := by
  interval_cases j <;> norm_num [degree,Nat.choose] <;>
    first | exact le_of_eq (by ring1) | linarith only [pow_le_pow_right₀ hp (by decide : 26 ≤ 27)] |
      linarith only [pow_le_pow_right₀ hp (by decide : 21 ≤ 24)]

theorem bad_bound (hp : 3 ≤ p) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (j : ℕ) (hj : j ≤ 4)
    (ha : Nat.card (Spaces p E (j+3)) ≤ 2*p^((j+3)*(9-(j+3))))
    (hi : Nat.card (Flats B (j+2)) ≤ 8*p^(8*(j+2)-1-(j+2)^2)) :
    Nat.card {A : family B // Bad B j A.val} ≤ 10*p^(degree j) := by
  let : Finite (Submodule (ZMod p) E) :=
    Finite.of_injective (fun W : Submodule (ZMod p) E => (W : Set E)) SetLike.coe_injective
  let X := Σ W : Spaces p E (j+3), Extending B W.val 0
  let Y := Σ z : Flats B (j+2) × ZMod p, Extending B z.1.val z.2
  let f : X ⊕ Y → {A : family B // Bad B j A.val} :=
    Sum.elim (fun z => ⟨z.2.val,Or.inl ⟨z.1.val,z.1.property,fun x hx =>
      (z.2.property x hx).trans (zero_smul _ _)⟩⟩)
      (fun z => ⟨z.2.val,Or.inr ⟨z.1.1.val,z.1.2,z.1.1.property.1,z.1.1.property.2,z.2.property⟩⟩)
  have hf : Function.Surjective f := by
    rintro ⟨A,h⟩
    rcases h with ⟨W,hw,hk⟩|⟨W,c,hw,ht,hk⟩
    · exact ⟨.inl ⟨⟨W,hw⟩,A,fun x hx => (hk x hx).trans (zero_smul _ _).symm⟩,rfl⟩
    exact ⟨.inr ⟨(⟨W,hw,ht⟩,c),A,hk⟩,rfl⟩
  have hx : Nat.card X ≤ Nat.card (Spaces p E (j+3))*p^((9-(j+3)).choose 2) := by
    refine sigma_bound _ fun W => ?_
    simpa only [W.property] using extension_bound hp hb hd W.val 0
  have hy : Nat.card Y ≤ Nat.card (Flats B (j+2) × ZMod p)*p^((9-(j+2)).choose 2) := by
    refine sigma_bound _ fun z => ?_
    simpa only [z.1.property.1] using extension_bound hp hb hd z.1.val z.2
  rw [Nat.card_prod,show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at hy
  refine (Nat.card_le_card_of_surjective _ hf).trans ?_
  rw [Nat.card_sum]
  exact (Nat.add_le_add (hx.trans (Nat.mul_le_mul_right _ ha))
    (hy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hi)))).trans (quota hj (by omega))

end CondensedAnalytic.OperatorIdeals.Further
