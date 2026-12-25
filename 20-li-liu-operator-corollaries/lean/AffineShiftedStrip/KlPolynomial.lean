import AffineShiftedStrip.PrimePowerChain
import AffineShiftedStrip.KlProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace AffineShiftedStrip.Kloosterman
open Finset Polynomial
noncomputable section
variable {ι : Type}

section Transfer
variable [DecidableEq ι] {S : ι → Type} [∀ i, CommRing (S i)] {R : Type} [CommRing R]
    (E : R ≃+* (∀ i, S i)) (ψ : AddChar R ℂ)

def component (i : ι) : AddChar (S i) ℂ where
  toFun x := ψ (E.symm (Pi.single i x))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intro x y; rw [Pi.single_add,map_add,AddChar.map_add_eq_mul]

theorem componentPrimitive (hψ : ψ.IsPrimitive) (i : ι) :
    (component E ψ i).IsPrimitive := by
  intro x hx ht
  have hn : E.symm (Pi.single i x) ≠ 0 := by
    intro h
    apply hx
    simpa using congrFun (congrArg E h) i
  apply hψ hn
  ext a
  have h := DFunLike.congr_fun ht (E a i)
  change ψ (E.symm (Pi.single i (x*E a i))) = 1 at h
  change ψ (E.symm (Pi.single i x) * a) = 1
  have hs : Pi.single (M:=S) i (x*E a i) = Pi.single i x * E a := by
    ext j
    by_cases k : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne k]
  rwa [hs,map_mul,E.symm_apply_apply] at h

variable [Fintype ι]
theorem decompose (x : R) : ψ x = crtCharacter (component E ψ) (E x) := by
  let g : ι → ∀ i, S i := fun i => Pi.single i (E x i)
  have identity (s : Finset ι) : ψ (E.symm (∑ i ∈ s, g i)) = ∏ i ∈ s, ψ (E.symm (g i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,map_add,AddChar.map_add_eq_mul,ih,prod_insert hi]
  have h := identity univ
  rw [show (∑ i, g i) = E x from univ_sum_single (E x),E.symm_apply_apply] at h
  exact h

variable [Fintype R] [DecidableEq R] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem transportKl (a b : R) :
    kl ψ a b = kl (crtCharacter (component E ψ)) (E a) (E b) := by
  refine Fintype.sum_equiv (Units.mapEquiv E.toMulEquiv).toEquiv _ _ fun x => ?_
  rw [decompose E ψ,map_add,map_mul,map_mul]
  rfl

include E in
theorem transferMoment (C : ∀ i, Chain (S i)) (hψ : ψ.IsPrimitive) :
    (∑ a : R, ∑ b : R, ‖kl ψ a b‖^4) ≤
      (∏ i, (((C i).e+2).choose 2 : ℝ)) * (Fintype.card R : ℝ)^4 *
      ∏ i, ((C i).q : ℝ)^((C i).e/3) := by
  rw [Fintype.card_congr E.toEquiv]
  refine le_trans (le_of_eq ?_) (productMoment C (component E ψ) (componentPrimitive E ψ hψ))
  refine Fintype.sum_equiv E.toEquiv _ _ fun a => Fintype.sum_equiv E.toEquiv _ _ fun b => ?_
  rw [transportKl E ψ]
  rfl
end Transfer

variable [Fintype ι] {K : Type} [Field K]

/-- Concrete Chinese remainder isomorphism at the full prime powers. -/
def polynomialCRT (p : ι → K[X]) (e : ι → ℕ) (hc : Pairwise (Function.onFun IsCoprime p)) :
    AdjoinRoot (∏ i, (p i)^(e i)) ≃+* (∀ i, AdjoinRoot ((p i)^(e i))) := by
  let J : ι → Ideal K[X] := fun i => Ideal.span {(p i)^(e i)}
  have hp : Pairwise (Function.onFun IsCoprime J) :=
    fun _ _ h => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc h).pow
  have h : Ideal.span {∏ i, (p i)^(e i)} = ⨅ i, J i := by
    rw [← Ideal.prod_span_singleton]
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=univ) (J:=J) (hp.set_pairwise _)
  exact (Ideal.quotEquivOfEq h).trans (Ideal.quotientInfRingEquivPiQuotient J hp)

variable [Fintype K]

abbrev polyFinite {p : K[X]} (hm : p.Monic) (e : ℕ) : Fintype (AdjoinRoot (p^e)) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' (hm.pow e)).equivFun.toEquiv.symm

def polynomialTower {p : K[X]} (hm : p.Monic) (hp : Irreducible p) :
    letI := polyFinite hm
    Tower p (Fintype.card K ^ p.natDegree) (fun e => AdjoinRoot (p^e)) := by
  letI := polyFinite hm
  refine ⟨hp.prime,by positivity,fun e => AdjoinRoot.mk _,fun _ => AdjoinRoot.mk_surjective,
    fun _ _ => AdjoinRoot.mk_eq_zero,?_⟩
  intro e
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' (hm.pow e)).equivFun.toEquiv,
    Fintype.card_fun,Fintype.card_fin,natDegree_pow,← pow_mul,mul_comm]

/-- No local valuation or local-character assumptions. A monic factorization
    is supplied as a finite family with pairwise coprime bases. -/
theorem polynomialFourthMoment (p : ι → K[X]) (e : ι → ℕ)
    (hm : ∀ i, (p i).Monic) (hp : ∀ i, Irreducible (p i))
    (hc : Pairwise (Function.onFun IsCoprime p))
    [Fintype (AdjoinRoot (∏ i, (p i)^(e i)))] [DecidableEq (AdjoinRoot (∏ i, (p i)^(e i)))]
    (ψ : AddChar (AdjoinRoot (∏ i, (p i)^(e i))) ℂ) (hψ : ψ.IsPrimitive) :
    (∑ a, ∑ b, ‖kl ψ a b‖^4) ≤
      (∏ i, (((e i)+2).choose 2 : ℝ)) *
      (Fintype.card (AdjoinRoot (∏ i, (p i)^(e i))) : ℝ)^4 *
      ∏ i, ((Fintype.card K ^ (p i).natDegree : ℕ) : ℝ)^(e i/3) := by
  classical
  let : ∀ i, Fintype (AdjoinRoot ((p i)^(e i))) := fun i => polyFinite (hm i) (e i)
  exact transferMoment (polynomialCRT p e hc) ψ
    (fun i => let := polyFinite (hm i); (polynomialTower (hm i) (hp i)).chain (e i)) hψ

end
end AffineShiftedStrip.Kloosterman
