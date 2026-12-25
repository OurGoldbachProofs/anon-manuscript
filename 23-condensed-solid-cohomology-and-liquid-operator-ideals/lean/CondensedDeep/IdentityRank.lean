import CondensedAnalytic.OperatorIdeals.C3Frames

/-! Nullity tails and the size of the open stratum of rectangular matrices
over a prime field. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
namespace CondensedDeep.Grass
open Module Finset
open CondensedAnalytic.OperatorIdeals.Geometry
open scoped Classical

variable {q ℓ c t : ℕ} [Fact q.Prime]
  {U V : Type} [AddCommGroup U] [AddCommGroup V]
  [Module (ZMod q) U] [Module (ZMod q) V] [Fintype U] [Fintype V]

lemma subspace_count (hq : 3 ≤ q) (hU : finrank (ZMod q) U = ℓ) (ht : t ≤ ℓ) :
    Nat.card {W : Submodule (ZMod q) U // finrank (ZMod q) W = t} ≤ 2*q^(t*(ℓ-t)) := by
  let P (W : Submodule (ZMod q) U) := finrank (ZMod q) W = t
  have h : ∀ W, P W → finrank (ZMod q) W = t := fun _ h => h
  have hh := Nat.card_le_card_of_injective _ (record_inj h)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := U),
    Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,hU] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < q) (t*t))
  refine (count_frames hq h).trans ((Nat.mul_le_mul_left 2 hh).trans_eq ?_)
  rw [mul_assoc,← pow_add,← pow_mul,← mul_add,Nat.sub_add_cancel ht,mul_comm t]

lemma contains_frame_space (W : Submodule (ZMod q) U) (h : t ≤ finrank (ZMod q) W) :
    ∃ L : {L : Submodule (ZMod q) U // finrank (ZMod q) L = t}, L.val ≤ W := by
  let b := Module.finBasis (ZMod q) W
  have hf := (b.linearIndependent.comp (Fin.castLE h)
    (Fin.castLE_injective h)).map' W.subtype W.ker_subtype
  refine ⟨⟨_,(finrank_span_eq_card hf).trans (Fintype.card_fin _)⟩,?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (b (Fin.castLE h i)).property

lemma hom_finite (U V : Type) [AddCommGroup U] [AddCommGroup V]
    [Module (ZMod q) U] [Module (ZMod q) V] [Fintype U] [Fintype V] :
    Finite (U →ₗ[ZMod q] V) :=
  Finite.of_injective (fun f : U →ₗ[ZMod q] V => (f : U → V)) LinearMap.coe_injective

lemma nullity_via_quotients (hU : finrank (ZMod q) U = ℓ) (hV : finrank (ZMod q) V = c)
    (t : ℕ) :
    Nat.card {A : U →ₗ[ZMod q] V // t ≤ finrank (ZMod q) (LinearMap.ker A)} ≤
      Nat.card {W : Submodule (ZMod q) U // finrank (ZMod q) W = t} * q^((ℓ-t)*c) := by
  let X := {A : U →ₗ[ZMod q] V // t ≤ finrank (ZMod q) (LinearMap.ker A)}
  let Y := {W : Submodule (ZMod q) U // finrank (ZMod q) W = t}
  let T (W : Y) := (U ⧸ W.val) →ₗ[ZMod q] V
  let (W : Y) : Finite (T W) := hom_finite (q := q) _ _
  choose W hW using fun A : X => contains_frame_space A.val.ker A.property
  let code (A : X) : Σ W : Y, T W := ⟨W A, (W A).val.liftQ A.val (hW A)⟩
  let read (z : Σ W : Y, T W) := z.2.comp z.1.val.mkQ
  have left (A : X) : read (code A) = A.val := (W A).val.liftQ_mkQ A.val (hW A)
  have hi : Function.Injective code := by
    intro A B e
    exact Subtype.ext ((left A).symm.trans ((congrArg read e).trans (left B)))
  have hs (W : Y) : Nat.card (T W) = q^((ℓ-t)*c) := by
    have hd := W.val.finrank_quotient_add_finrank
    rw [hU,W.property] at hd
    have he : finrank (ZMod q) (U ⧸ W.val) = ℓ - t := by omega
    unfold T
    rw [Module.natCard_eq_pow_finrank (K := ZMod q),Module.finrank_linearMap,
      he,hV,Nat.card_eq_fintype_card,ZMod.card]
  refine (Nat.card_le_card_of_injective code hi).trans_eq ?_
  rw [Nat.card_sigma]
  simp only [hs,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  rfl

theorem rank_deficiency_count (hq : 3 ≤ q)
    (hU : finrank (ZMod q) U = ℓ) (hV : finrank (ZMod q) V = c) (hc : ℓ ≤ c)
    (ht : t ≤ ℓ) :
    Nat.card {A : U →ₗ[ZMod q] V // t ≤ finrank (ZMod q) (LinearMap.ker A)} *
      q^(t*(c-ℓ+t)) ≤ 2*q^(ℓ*c) := by
  have he : t*(ℓ-t) + (ℓ-t)*c + t*(c-ℓ+t) = ℓ*c := by
    have h₁ := Nat.sub_add_cancel ht
    have h₂ := Nat.sub_add_cancel hc
    nlinarith only [congrArg (fun n => n*t) h₁,congrArg (fun n => n*c) h₁,
      congrArg (fun n => t*n) h₂]
  have h := (nullity_via_quotients hU hV t).trans
    (Nat.mul_le_mul_right _ (subspace_count hq hU ht))
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  rw [mul_assoc 2,← pow_add,mul_assoc 2,← pow_add,he]

theorem rank_injective_count (hq : 3 ≤ q)
    (hU : finrank (ZMod q) U = ℓ) (hV : finrank (ZMod q) V = c) (hc : ℓ ≤ c) :
    q^(ℓ*c) ≤ Nat.card {A : U →ₗ[ZMod q] V // Function.Injective A} * 2 := by
  let := hom_finite (q := q) U V
  let b := Module.finBasisOfFinrankEq (ZMod q) U hU
  let mk (s : {s : Fin ℓ → V // LinearIndependent (ZMod q) s}) :
      {A : U →ₗ[ZMod q] V // Function.Injective A} :=
    ⟨b.constr (ZMod q) s.val,b.injective_constr_of_linearIndependent s.property⟩
  have hi : Function.Injective mk := by
    intro x y h
    exact Subtype.ext ((b.constr (ZMod q)).injective (congrArg Subtype.val h))
  have h := Nat.card_le_card_of_injective mk hi
  rw [card_linearIndependent (hV.symm ▸ hc : ℓ ≤ finrank (ZMod q) V),ZMod.card,hV] at h
  have hh (i : Fin ℓ) : (q^ℓ-q^i.val)*q^(c-ℓ) ≤ q^c - q^i.val := by
    rw [Nat.sub_mul,mul_comm (q^ℓ),Nat.pow_sub_mul_pow _ hc]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)) _
  have h₁ := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin] at h₁
  calc
    _ = q^(ℓ*ℓ) * (q^(c-ℓ))^ℓ := by
      rw [← pow_mul,← pow_add,mul_comm (c-ℓ),← mul_add,Nat.add_sub_of_le hc]
    _ ≤ 2 * (∏ i : Fin ℓ, (q^ℓ-q^i.val)) * (q^(c-ℓ))^ℓ :=
      Nat.mul_le_mul_right _ (frames_lower hq ℓ)
    _ ≤ _ := by rw [mul_assoc,mul_comm _ 2]; exact Nat.mul_le_mul_left _ (h₁.trans h)

end CondensedDeep.Grass
