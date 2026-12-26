import GraphMatroidZenithCore.LatinNormalize
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Exchange of row and symbol coordinates on normalized Latin squares. -/

noncomputable section
namespace GraphMatroidZenith
open Equiv Equiv.Perm Finset

variable {ι : Type*} {a : ι}

abbrev ReducedSquare (a : ι) := {P // LatinReduced a P}

def latinColumn (P : ReducedSquare a) (j : ι) : Perm ι := Equiv.ofBijective _ (P.property.1 j)

theorem latinExchange_function (P : ReducedSquare a) (s : ι) :
    Function.Bijective (fun j => (latinColumn P j).symm s) := by
  have h (i j : ι) : (latinColumn P j).symm s = i ↔ s = P.val i j :=
    Equiv.symm_apply_eq (latinColumn P j)
  constructor
  · intro i j hij
    exact (P.val ((latinColumn P j).symm s)).injective
      (((h _ i).mp hij).symm.trans ((h _ j).mp rfl))
  · intro i
    exact ⟨(P.val i).symm s,(h _ _).mpr (Equiv.apply_symm_apply _ _).symm⟩

def latinExchange (P : ReducedSquare a) : LatinArray ι :=
  fun s => Equiv.ofBijective _ (latinExchange_function P s)

theorem latinExchange_spec (P : ReducedSquare a) (s j i : ι) :
    latinExchange P s j = i ↔ s = P.val i j := Equiv.symm_apply_eq (latinColumn P j)

def latinDual (P : ReducedSquare a) : ReducedSquare a :=
  ⟨fun i => latinExchange P i * (latinExchange P a)⁻¹, by
    refine ⟨fun j => (latinColumn P ((latinExchange P a)⁻¹ j)).symm.bijective,?_,?_⟩
    · intro i
      rw [mul_apply,Perm.inv_def, show (latinExchange P a).symm a = a from
        (Equiv.symm_apply_eq _).mpr ((latinExchange_spec P _ _ _).mpr (P.property.2.1 a).symm).symm]
      exact (latinExchange_spec P _ _ _).mpr (P.property.2.1 i).symm
    · exact mul_inv_cancel _⟩

theorem latinDual_exchange (P : ReducedSquare a) (i : ι) :
    latinExchange (latinDual P) i = P.val i * (latinExchange P a)⁻¹ := by
  ext j
  apply (latinExchange_spec _ _ _ _).mpr
  change i = latinExchange P (P.val i ((latinExchange P a)⁻¹ j)) ((latinExchange P a)⁻¹ j)
  exact ((latinExchange_spec P _ _ _).mpr rfl).symm

theorem latinDual_twice (P : ReducedSquare a) : latinDual (latinDual P) = P := by
  apply Subtype.ext
  funext i
  change latinExchange (latinDual P) i * (latinExchange (latinDual P) a)⁻¹ = _
  rw [latinDual_exchange,latinDual_exchange,P.property.2.2,one_mul,inv_inv,inv_mul_cancel_right]

variable [Fintype ι] [DecidableEq ι]

theorem latinSwap_sign (ι : Type*) [Fintype ι] [DecidableEq ι] :
    sign (Equiv.prodComm ι ι) = (-1)^(Fintype.card ι).choose 2 := by
  let σ : Perm (ι × ι) := Equiv.prodComm _ _
  have he : σ ^ 2 = 1 := by rw [sq]; ext x <;> rfl
  let e : ι ≃ Function.fixedPoints σ :=
    { toFun := fun i => ⟨(i,i),rfl⟩
      invFun := fun x => x.val.1
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Prod.ext rfl (show x.val.1 = x.val.2 from congrArg Prod.snd (show σ x.val = x.val from x.property))) }
  rw [sign_of_pow_two_eq_one he, ← Fintype.card_congr e,Fintype.card_prod,
    Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]

theorem latinPair_sign (P : ReducedSquare a) :
    latinParity P.val * latinParity (latinColumn P) =
    (-1 : ℤ)^(Fintype.card ι).choose 2 * latinParity (latinExchange P) := by
  have hx : (prodCongrRight P.val : Perm (ι × ι)) = prodComm ι ι *
      (prodCongrRight (latinExchange P) : Perm (ι × ι)) * prodCongrLeft (latinColumn P) := by
    ext ⟨i,j⟩
    · exact ((latinExchange_spec P (P.val i j) j i).mpr rfl).symm
    · rfl
  have h := congrArg sign hx
  rw [map_mul,map_mul,latinSwap_sign,sign_prodCongrRight,sign_prodCongrRight,
    sign_prodCongrLeft] at h
  simp only [latinParity, ← Units.coe_prod, h, ← Units.val_mul, mul_assoc,
    Int.units_mul_self, mul_one]
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]

open scoped Classical in
def latinRowColumn (a : ι) : ℤ :=
  ∑ P : ReducedSquare a, latinParity P.val * latinParity (latinColumn P)

theorem latinRowColumn_eq (a : ι) (hn : Even (Fintype.card ι)) :
    latinRowColumn a = (-1 : ℤ)^(Fintype.card ι).choose 2 * latinSigned a := by
  classical
  let e : ReducedSquare a ≃ ReducedSquare a :=
    ⟨latinDual,latinDual,latinDual_twice,latinDual_twice⟩
  unfold latinRowColumn latinSigned
  rw [← Equiv.sum_comp e (fun P => latinParity P.val), Finset.mul_sum]
  refine sum_congr rfl ?_
  intro P _
  have hs : ((latinExchange P a).sign : ℤ)^Fintype.card ι = 1 := by
    rcases Int.units_eq_one_or (latinExchange P a).sign with h|h
    · simp [h]
    · simp [h,hn.neg_one_pow]
  rw [latinPair_sign]
  congr 1
  change latinParity (latinExchange P) = latinParity (latinDual P).val
  simp only [latinParity,latinDual,map_mul,sign_inv,Units.val_mul,prod_mul_distrib,
    prod_const,card_univ,hs,mul_one]

end GraphMatroidZenith
