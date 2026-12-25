import CondensedAnalytic.OperatorIdeals.C3Skew

/-! Counting exceptional skew maps. Only two incidences in an ordered
isotropic frame need quadratic constraints for this bound. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Finset Module
open scoped Classical

lemma sigma_bound {X : Type} [Finite X] {Y : X → Type} [∀ x, Finite (Y x)]
    (D : ℕ) (hh : ∀ x, Nat.card (Y x) ≤ D) :
    Nat.card (Σ x, Y x) ≤ Nat.card X * D := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma,Nat.card_eq_fintype_card]
  simpa using sum_le_sum (s := univ) fun x _ => hh x

variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  [Fintype E] {B : LinearMap.BilinForm (ZMod p) E}

abbrev Spaces (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E] [Module (ZMod p) E] (r : ℕ) :=
  {W : Submodule (ZMod p) E // finrank (ZMod p) W = r}

abbrev Flats (B : LinearMap.BilinForm (ZMod p) E) (r : ℕ) :=
  {W : Submodule (ZMod p) E // finrank (ZMod p) W = r ∧ Totally B W}

abbrev Extending (B : LinearMap.BilinForm (ZMod p) E) (W : Submodule (ZMod p) E) (c : ZMod p) :=
  {A : family B // ∀ x ∈ W, A.val x = c • x}

def degree (j : ℕ) := if j = 3 then 6 else 18-3*j

lemma quota {p j : ℕ} (hj : j ≤ 3) (hp : 1 ≤ p) :
    2*p^((j+3)*(7-(j+3))) * p^((7-(j+3)).choose 2) +
      8*p^(6*(j+2)-1-(j+2)^2)*p * p^((7-(j+2)).choose 2)
       ≤ 10*p^(degree j) := by
  interval_cases j <;> norm_num [degree,Nat.choose] <;>
    first | exact le_of_eq (by ring1) | linarith only [pow_le_pow_right₀ hp (by decide : 11 ≤ 12)]

theorem bad_bound (hp : 3 ≤ p) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 7)
    (j : ℕ) (hj : j ≤ 3)
    (ha : Nat.card (Spaces p E (j+3)) ≤ 2*p^((j+3)*(7-(j+3))))
    (hi : Nat.card (Flats B (j+2)) ≤ 8*p^(6*(j+2)-1-(j+2)^2)) :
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
  have hx : Nat.card X ≤ Nat.card (Spaces p E (j+3))*p^((7-(j+3)).choose 2) := by
    refine sigma_bound _ fun W => ?_
    simpa only [W.property] using extension_bound hp hb hd W.val 0
  have hy : Nat.card Y ≤ Nat.card (Flats B (j+2) × ZMod p)*p^((7-(j+2)).choose 2) := by
    refine sigma_bound _ fun z => ?_
    simpa only [z.1.property.1] using extension_bound hp hb hd z.1.val z.2
  rw [Nat.card_prod,show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at hy
  refine (Nat.card_le_card_of_surjective _ hf).trans ?_
  rw [Nat.card_sum]
  exact (Nat.add_le_add (hx.trans (Nat.mul_le_mul_right _ ha))
    (hy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hi)))).trans (quota hj (by omega))

end CondensedAnalytic.OperatorIdeals.Geometry
