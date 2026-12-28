import NoetherCalogeroMoserAndBrauerObstructions.NcmFMonomialFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

def productCoordinate (p : ℕ) := Signed.productRoot k n ^ (m/p)

theorem reflection_fixed {ζ : k} (hz : IsPrimitiveRoot ζ m) (p : ℕ) :
    reflectionField k m n p = powerBase k m n ⊔ adjoin k {productCoordinate k m n p} := by
  apply fixed_monomial k m n hz _ _ le_sup_left
  intro σ π c h
  rw [fixingSubgroup_sup, Subgroup.mem_inf, Signed.fixingGenerated]
  simp only [acts_base k m n h, Set.mem_singleton_iff, forall_eq, true_and,
    productCoordinate, map_pow, monomial_product k m n h, mul_pow]
  rw [← map_pow]
  constructor
  · intro he
    apply (algebraMap k (ratField k n)).injective
    apply mul_right_cancel₀ (pow_ne_zero (m / p) (Signed.productRoot_ne k n))
    rw [map_one, one_mul, he]
  · intro he
    rw [he, map_one, one_mul]

theorem terminal_product (p : ℕ) (hp : p ∣ m) (i : Fin n) (hi : i.val = n-1) :
    powerMap k m n (elemVar k n i) = productCoordinate k m n p ^ p := by
  rw [Signed.elementalLast k n i hi, map_prod, productCoordinate, ← pow_mul,
    Nat.div_mul_cancel hp, Signed.productRoot, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => powerMap_root k m n j

def reflectionTuple (p : ℕ) :=
  replaceTerminal (powerMap k m n ∘ elemVar k n) (productCoordinate k m n p)

theorem reflection_basis {ζ : k} (hz : IsPrimitiveRoot ζ m) (p : ℕ) (hp : p ∣ m)
    (hn : 1 ≤ n) :
    reflectionField k m n p = adjoin k (Set.range (reflectionTuple k m n p)) := by
  let t := productCoordinate k m n p
  let T := powerBase k m n
  let L := adjoin k (Set.range (reflectionTuple k m n p))
  have hm (i : Fin n) : reflectionTuple k m n p i ∈ L := subset_adjoin k _ (Set.mem_range_self i)
  have hw : t ∈ L := by simpa [reflectionTuple, replaceTerminal, t] using hm ⟨n-1, by omega⟩
  rw [reflection_fixed k m n hz p]
  apply le_antisymm
  · apply sup_le _ (adjoin_simple_le_iff.mpr hw)
    rw [powerBaseFormula, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val = n - 1
    · rw [Function.comp_apply, terminal_product k m n p hp i hi]
      exact pow_mem hw _
    · simpa [reflectionTuple, replaceTerminal, hi] using hm i
  · apply adjoin_le_iff.mpr
    have hleft : T ≤ T ⊔ adjoin k {t} := le_sup_left
    have hright : adjoin k {t} ≤ T ⊔ adjoin k {t} := le_sup_right
    rintro _ ⟨i,rfl⟩
    unfold reflectionTuple replaceTerminal
    split
    · exact hright (mem_adjoin_simple_self k t)
    · exact hleft ((map_mem_map _ _).mpr (elemVar_mem k n i))

/-- No restriction on the characteristic beyond existence of a primitive root. -/
def reflectionEquiv {ζ : k} (hz : IsPrimitiveRoot ζ m) (p : ℕ) (hp : p ∣ m)
    (hn : 1 ≤ n) : reflectionField k m n p ≃ₐ[k] ratField k n := by
  have hK : powerBase k m n ≤ reflectionField k m n p := by
    rw [reflection_fixed k m n hz p]; exact le_sup_left
  have h := reflection_basis k m n hz p hp hn
  have hi : Algebra.IsAlgebraic (reflectionField k m n p) (ratField k n) := by
    let := (powerGalois k m n hz _ hK).1
    exact Algebra.IsAlgebraic.of_finite _ _
  rw [h] at hi
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (reflectionTuple k m n p)))
      (ratField k n) := isAlgebraic_adjoin_iff_top.mp hi
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k
    (reflectionTuple k m n p) (elemVar_independent k n).lift_cardinalMk_le_trdeg
  exact (equivOfEq h).trans ht.1.aevalEquivField.symm

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
