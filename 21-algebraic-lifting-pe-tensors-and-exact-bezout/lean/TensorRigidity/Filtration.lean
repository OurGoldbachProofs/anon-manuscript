import TensorRigidity.MinorCard
import TensorRigidity.MinorCubic
import TensorRigidity.PencilBinary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Chart
open Minor Polynomial Finset
open scoped Pointwise

variable {K E ι σ β : Type} [Field K]

def rees (y : ι → E → K) : Subalgebra K (Polynomial (E → K)) where
  carrier := {p | ∀ n, p.coeff n ∈ stage y ^ n}
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro i hi
    have eq : i.1 + i.2 = n := by simpa using hi
    rw [← eq, pow_add]
    exact Submodule.mul_mem_mul (hp _) (hq _)
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]
    exact Submodule.add_mem _ (hp n) (hq n)
  algebraMap_mem' := by
    intro r n
    rw [Polynomial.algebraMap_apply, coeff_C]
    split
    · subst n
      rw [pow_zero]
      exact Submodule.algebraMap_mem r
    · exact Submodule.zero_mem _
  zero_mem' := by intro n; simp
  one_mem' := by
    intro n
    rw [coeff_one]
    split
    · subst n
      rw [pow_zero, ← map_one (algebraMap K (E → K))]
      exact Submodule.algebraMap_mem 1
    · exact Submodule.zero_mem _

def tag (y : ι → E → K) (v : E → K) (hv : v ∈ stage y) : rees y :=
  ⟨C v * X, by
    intro n
    rw [← pow_one X, coeff_C_mul_X_pow]
    split
    · subst n
      rwa [pow_one]
    · exact Submodule.zero_mem _⟩

def parameter (y : ι → E → K) := tag y 1 (one_stage y)
def lower (y : ι → E → K) : Ideal (rees y) := Ideal.span {parameter y}
abbrev residue {R : Type} [CommRing R] (r : R) := R ⧸ Ideal.span {r}
def reduceAt {R : Type} [CommRing R] (r : R) : R →+* residue r :=
  Ideal.Quotient.mk (Ideal.span {r})
theorem reduceAt_zero {R : Type} [CommRing R] (r x : R) :
    reduceAt r x = 0 ↔ r ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
abbrev Gr (y : ι → E → K) := residue (parameter y)
abbrev symbol (y : ι → E → K) := reduceAt (parameter y)

theorem param_zero (y : ι → E → K) : symbol y (parameter y) = 0 :=
  (reduceAt_zero _ _).mpr dvd_rfl

theorem product_drop (y : ι → E → K) (L : ℕ) (z : Fin (L+1) → E → K)
    (hz : ∀ i, z i ∈ stage y)
    (h : ∏ i, symbol y (tag y (z i) (hz i)) = 0) :
    (∏ i, z i) ∈ stage y ^ L := by
  rw [← map_prod] at h
  obtain ⟨p, hp⟩ := (reduceAt_zero _ _).mp h
  have e := congrArg (rees y).val hp
  rw [map_prod, map_mul] at e
  change ∏ i, C (z i) * X = C (1 : E → K) * X * p.val at e
  rw [prod_mul_distrib, ← map_prod, prod_const, card_univ, Fintype.card_fin, map_one, one_mul] at e
  have hc := congrArg (fun q : Polynomial (E → K) => q.coeff (L+1)) e
  simp only [coeff_C_mul_X_pow, ↓reduceIte, coeff_X_mul] at hc
  rw [hc]
  exact p.property L

theorem drop (y : ι → E → K) (L : ℕ)
    (h : Ideal.span (Set.range (fun i => symbol y (tag y (y i) (coord_stage y i)))) ^
      (L+1) = ⊥) : stage y ^ (L+1) ≤ stage y ^ L := by
  let J := Ideal.span (Set.range (fun i => symbol y (tag y (y i) (coord_stage y i))))
  conv_lhs => rw [stage, Submodule.span_pow]
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨z,hz,rfl⟩ := Set.mem_pow_iff_prod.mp hv
  have ht (i) : z i ∈ stage y := Submodule.subset_span (hz i)
  apply product_drop y L z ht
  have hj : ∀ i, symbol y (tag y (z i) (ht i)) ∈ J := by
    intro i
    suffices ∀ a : E → K, a ∈ Set.range (fun j : Option ι => j.elim 1 y) →
        ∀ ha : a ∈ stage y, symbol y (tag y a ha) ∈ J from this _ (hz i) _
    rintro a ⟨j,rfl⟩ ha
    cases j with
    | none => exact (param_zero y).symm ▸ J.zero_mem
    | some j => exact Ideal.subset_span (Set.mem_range_self j)
  have hmem : (∏ i, symbol y (tag y (z i) (ht i))) ∈ J ^ (L+1) := by
    have hh : ∀ s : Finset (Fin (L+1)), ∏ i ∈ s, symbol y (tag y (z i) (ht i)) ∈
        J ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
        exact Ideal.mul_mem_mul (hj i) ih
    simpa only [card_univ, Fintype.card_fin] using hh univ
  rw [show J ^ (L+1) = ⊥ from h] at hmem
  exact hmem

def grid (y : ι → E → K) (Y : ι → σ → E → K)
    (hY : ∀ i a, Y i a ∈ stage y) : Matrix ι σ (Gr y) :=
  Matrix.of fun i a => symbol y (tag y _ (hY i a))

theorem quadratic_drop [Fintype σ] (y : ι → E → K) (Y : ι → σ → E → K)
    (hY : ∀ i a, Y i a ∈ stage y) (B : Matrix σ σ K) (i j : ι)
    (h : pair (algebraMap K (E → K)) B (Y i) (Y j) ∈ stage y) :
    pair ((symbol y).comp (algebraMap K (rees y))) B (grid y Y hY i) (grid y Y hY j) = 0 := by
  have e : pair (algebraMap K (rees y)) B (fun a => tag y _ (hY i a))
      (fun b => tag y _ (hY j b)) = parameter y * tag y _ h := by
    have inj : Function.Injective (rees y).val := fun _ _ h => Subtype.ext h
    apply inj
    simp only [pair, map_sum, map_mul]
    simp only [tag, parameter, Subalgebra.val_apply,
      Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply, map_one, one_mul, map_sum, map_mul, mul_sum, sum_mul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have he := pair_map (symbol y) (algebraMap K (rees y)) B (fun a => tag y _ (hY i a))
    (fun b => tag y _ (hY j b))
  rw [e, map_mul, param_zero, zero_mul] at he
  exact he

end TensorRigidity.Chart
