import AlgebraicLifting.Core.Height

/-!
Pass from a prime in the special fiber to its generic coordinates. The
isolation test says that any such field of coordinates is algebraic over
the base. Hence the prime quotient is a field, and the prime equals the
ideal of the specified point. The strict height inequality then applies.
-/
noncomputable section
namespace AlgebraicLifting.Core

open MvPolynomial IntermediateField
variable {K ι σ : Type} [Field K]

/-- Coordinates of the generic point of a prime ideal. -/
def primeCoordinates (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    σ → FractionRing (MvPolynomial σ K ⧸ P) :=
  (IsScalarTower.toAlgHom K _ _).comp (Ideal.Quotient.mkₐ K P) ∘ X

theorem primeCoordinates_eval (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (a : MvPolynomial σ K) :
    aeval (primeCoordinates P) a =
      algebraMap _ (FractionRing (MvPolynomial σ K ⧸ P)) (Ideal.Quotient.mk P a) := by
  unfold primeCoordinates
  rw [← aeval_unique]
  rfl

theorem primeCoordinates_zero_iff (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (a : MvPolynomial σ K) :
    aeval (primeCoordinates P) a = 0 ↔ a ∈ P := by
  rw [primeCoordinates_eval, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

/-- A set containing the generic coordinates generates their fraction field. -/
theorem primeCoordinates_generate (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    {s : Set (FractionRing (MvPolynomial σ K ⧸ P))}
    (h : ∀ i, primeCoordinates P i ∈ adjoin K s) : adjoin K s = ⊤ := by
  let Q := MvPolynomial σ K ⧸ P
  let E := FractionRing Q
  let L := adjoin K s
  have hm (z : Q) : algebraMap Q E z ∈ L := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← primeCoordinates_eval]
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact L.algebraMap_mem _
    | add a b ha hb =>
      rw [map_add]
      exact L.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul, aeval_X]
      exact L.mul_mem ha (h i)
  apply top_unique
  intro z _
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective Q z
  exact L.div_mem (hm x) (hm y)

theorem prime_maximal_of_algebraic (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (h : Algebra.IsAlgebraic K (FractionRing (MvPolynomial σ K ⧸ P))) : P.IsMaximal := by
  let Q := MvPolynomial σ K ⧸ P
  let E := FractionRing Q
  have halg : Algebra.IsAlgebraic K Q :=
    Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom K Q E) (IsFractionRing.injective Q E)
  have := Algebra.isAlgebraic_iff_isIntegral.mp halg
  exact Ideal.Quotient.maximal_of_isField P (isField_of_isIntegral_of_isField' (Field.toIsField K))

theorem specialFiberPrime (f g : ι → MvPolynomial ι K) (x : ι → K)
    (hi : ∀ (E : Type) [Field E] [Algebra K E] (t : ι → E),
      adjoin K (Set.range t) = ⊤ → (∀ i, aeval t (f i) = 0) →
      (∀ a : MvPolynomial ι K, aeval t a = 0 → eval x a = 0) → Algebra.IsAlgebraic K E)
    (P : Ideal (MvPolynomial (Option ι) K)) [P.IsPrime]
    (hf : ∀ i, rename some (f i) + X none * rename some (g i) ∈ P)
    (hx : P ≤ RingHom.ker (eval (Option.elim · 0 x))) (hX : X none ∈ P) :
    P = RingHom.ker (eval (Option.elim · 0 x)) := by
  let E := FractionRing (MvPolynomial (Option ι) K ⧸ P)
  let t : ι → E := primeCoordinates P ∘ some
  have hz : primeCoordinates P none = 0 := by
    simpa only [aeval_X] using (primeCoordinates_zero_iff P _).mpr hX
  have ha : adjoin K (Set.range t) = ⊤ := by
    apply primeCoordinates_generate P
    rintro (_ | i)
    · rw [hz]; exact zero_mem _
    · exact subset_adjoin _ _ (Set.mem_range_self (f := t) i)
  have he (i) : aeval t (f i) = 0 := by
    have he' := (primeCoordinates_zero_iff P _).mpr (hf i)
    rw [map_add, map_mul, aeval_X, hz, zero_mul, add_zero, aeval_rename] at he'
    exact he'
  have hs (a : MvPolynomial ι K) (h : aeval t a = 0) : eval x a = 0 := by
    have hmem : rename some a ∈ P := by
      rw [← primeCoordinates_zero_iff, aeval_rename]
      exact h
    have hh := hx hmem
    rw [RingHom.mem_ker, eval_rename] at hh
    exact hh
  exact (prime_maximal_of_algebraic P (hi E t ha he hs)).eq_of_le
    (RingHom.ker_isPrime _).ne_top hx

/-- A one-parameter deformation of a square system has a component through
each isolated zero of the special fiber that leaves that fiber. -/
theorem isolatedPrime [Fintype ι] (f g : ι → MvPolynomial ι K) (x : ι → K)
    (h : ∀ i, eval x (f i) = 0)
    (hi : ∀ (E : Type) [Field E] [Algebra K E] (t : ι → E),
      adjoin K (Set.range t) = ⊤ → (∀ i, aeval t (f i) = 0) →
      (∀ a : MvPolynomial ι K, aeval t a = 0 → eval x a = 0) → Algebra.IsAlgebraic K E) :
    ∃ P : Ideal (MvPolynomial (Option ι) K), P.IsPrime ∧
      (∀ i, rename some (f i) + X none * rename some (g i) ∈ P) ∧
      P ≤ RingHom.ker (eval (Option.elim · 0 x)) ∧ X none ∉ P := by
  let F := fun i => rename some (f i) + X none * rename some (g i)
  let y : Option ι → K := (Option.elim · 0 x)
  have hF : Ideal.span (Set.range F) ≤ RingHom.ker (eval y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change eval y (F i) = 0
    simp only [F, map_add, map_mul, eval_X, eval_rename,
      show y none = 0 from rfl, zero_mul, add_zero, show y ∘ some = x from rfl, h]
  have hI (P : Ideal (MvPolynomial (Option ι) K)) (hp : P.IsPrime)
      (hle : Ideal.span (Set.range F) ≤ P) (hx : P ≤ RingHom.ker (eval y)) (hX : X none ∈ P) :
      P = RingHom.ker (eval y) :=
    specialFiberPrime f g x hi P (fun i => hle (Ideal.subset_span (Set.mem_range_self i))) hx hX
  obtain ⟨P, hp, hle, hx, hX⟩ := primeAvoidingParameter F y hF hI
  exact ⟨P, hp, fun i => hle (Ideal.subset_span (Set.mem_range_self i)), hx, hX⟩

end AlgebraicLifting.Core
