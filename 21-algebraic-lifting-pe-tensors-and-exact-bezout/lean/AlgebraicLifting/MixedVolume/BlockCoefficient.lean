import AlgebraicLifting.Core.LatticeSimplex
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! # Polarization and the multihomogeneous coefficient

Inclusion-exclusion on the missed rows counts permutations. Assigning
rows to blocks, a given occupancy vector contributes one independent
factorial per block. The identities hold for empty blocks as well. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset Equiv MvPolynomial
variable {ι β : Type} [Fintype ι]

/-- The exponent of the variable associated to a block is its size. -/
def blockPowers (τ : ι → β) : β →₀ ℕ := ∑ i, Finsupp.single (τ i) 1

theorem blockPowers_apply [DecidableEq β] (τ : ι → β) (j : β) :
    blockPowers τ j = Fintype.card {i // τ i = j} := by
  simp only [blockPowers, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_boole,
    Fintype.card_subtype, Nat.cast_id]

/-- A row assignment has permutations realizing it exactly when the
two functions have the same number of coordinates over every block. -/
def permFiberEquiv (τ g : ι → β) :
    {σ : Perm ι // τ ∘ σ = g} ≃ (∀ j : β, {i // g i = j} ≃ {i // τ i = j}) where
  toFun σ j := σ.val.subtypeEquiv (fun k => by rw [← congrFun σ.property k]; rfl)
  invFun e := ⟨ofFiberEquiv e, funext (ofFiberEquiv_map e)⟩
  left_inv σ := by
    apply Subtype.ext
    exact Equiv.ext fun _ => rfl
  right_inv e := by
    funext j
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

variable [Fintype β]

/-- Coefficient in the product of the row degree forms. -/
def multihomCoeff (τ : ι → β) (d : ι → β → ℕ) : ℕ :=
  (∏ i, ∑ j, C (d i j) * X j).coeff (blockPowers τ)

theorem multihomCoeff_assignments [DecidableEq ι] [DecidableEq β]
    (τ : ι → β) (d : ι → β → ℕ) :
    multihomCoeff τ d =
      ∑ g : ι → β, if blockPowers g = blockPowers τ then ∏ i, d i (g i) else 0 := by
  have h (g : ι → β) (s : Finset ι) :
      (∏ i ∈ s, C (d i (g i)) * X (g i)) =
        monomial (∑ i ∈ s, Finsupp.single (g i) 1) (∏ i ∈ s, d i (g i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, ih, C_mul_X_eq_monomial, monomial_mul_monomial, sum_insert hi, prod_insert hi]
  unfold multihomCoeff
  rw [Fintype.prod_sum (fun i j => C (d i j) * X j), coeff_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [h, coeff_monomial]
  rfl

theorem permFiberCard [DecidableEq ι] [DecidableEq β] (τ g : ι → β) :
    Fintype.card {σ : Perm ι // τ ∘ σ = g} =
      if blockPowers g = blockPowers τ then ∏ j, (blockPowers τ j).factorial else 0 := by
  rw [Fintype.card_congr (permFiberEquiv τ g)]
  split_ifs with h
  · rw [Fintype.card_pi]
    refine prod_congr rfl fun j _ => ?_
    have hc : Fintype.card {i // g i = j} = Fintype.card {i // τ i = j} := by
      rw [← blockPowers_apply, h, blockPowers_apply]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), hc, blockPowers_apply]
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun e => h (Finsupp.ext fun j => ?_)⟩
  rw [blockPowers_apply, blockPowers_apply]
  exact Fintype.card_congr (e j)

theorem permBlockSum [DecidableEq ι] [DecidableEq β] (τ : ι → β) (d : ι → β → ℕ) :
    (∑ σ : Perm ι, ∏ i, d i (τ (σ i))) =
      multihomCoeff τ d * ∏ j, (blockPowers τ j).factorial := by
  rw [multihomCoeff_assignments, sum_mul, ← Fintype.sum_fiberwise (fun σ : Perm ι => τ ∘ σ)]
  refine sum_congr rfl fun g _ => ?_
  have he (σ : {σ : Perm ι // τ ∘ σ = g}) (i : ι) : τ (σ.val i) = g i := congrFun σ.property i
  simp only [he, sum_const, card_univ, smul_eq_mul, permFiberCard]
  split <;> simp [mul_comm]

/-- Inclusion-exclusion formula for a permanent, using a square matrix
whose entries take values in any commutative ring. -/
theorem polarizeRows {R : Type} [CommRing R] [DecidableEq ι] (a : ι → ι → R) :
    (∑ s ∈ (univ : Finset ι).powerset, (-1 : R) ^ (Fintype.card ι - s.card) *
      ∏ j, ∑ i ∈ s, a i j) = ∑ σ : Perm ι, ∏ i, a i (σ i) := by
  classical
  let miss := fun i : ι => univ.filter (fun g : ι → ι => ∀ j, g j ≠ i)
  let w := fun g : ι → ι => ∏ j, a (g j) j
  have hm (g : ι → ι) :
      g ∈ univ.inf (fun i => (miss i)ᶜ) ↔ Function.Surjective g := by
    simp [mem_inf, miss, Function.Surjective]
  have h (s : Finset ι) :
      (∏ j, ∑ i ∈ s, a i j) = ∑ g ∈ sᶜ.inf miss, w g := by
    have hd : sᶜ.inf miss = univ.filter (fun g : ι → ι => ∀ j, g j ∈ s) := by
      ext g
      simp only [mem_inf, mem_compl, miss, mem_filter, mem_univ, true_and]
      constructor
      · intro hg j
        exact by_contra fun hn => hg (g j) hn j rfl
      · exact fun hg i hi j he => hi (he ▸ hg j)
    rw [hd, sum_filter]
    have he (j) : (∑ i ∈ s, a i j) = ∑ i, if i ∈ s then a i j else 0 := by
      rw [sum_ite_mem, univ_inter]
    simp_rw [he]
    rw [Fintype.prod_sum (fun j i => if i ∈ s then a i j else 0)]
    simp only [prod_ite_zero, mem_univ, forall_const, w]
  refine Eq.trans ?_ ((inclusion_exclusion_sum_inf_compl univ miss w).symm.trans ?_)
  · refine sum_bijective (fun s => sᶜ) (Function.Involutive.bijective compl_compl)
      (fun _ => by simp) ?_
    intro s _
    rw [card_compl, h, zsmul_eq_mul]
    push_cast
    rfl
  symm
  refine sum_bij (fun σ _ => σ.symm) (fun σ _ => (hm _).mpr σ.symm.surjective) ?_ ?_ ?_
  · intro σ _ ρ _ he
    exact congrArg Equiv.symm (show σ.symm = ρ.symm from Equiv.ext (congrFun he))
  · intro g hg
    let σ := ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨(hm g).mp hg, rfl⟩)
    exact ⟨σ.symm, mem_univ _, rfl⟩
  · intro σ _
    refine Fintype.prod_equiv σ _ _ (fun i => ?_)
    simp

end AlgebraicLifting.MixedVolume
