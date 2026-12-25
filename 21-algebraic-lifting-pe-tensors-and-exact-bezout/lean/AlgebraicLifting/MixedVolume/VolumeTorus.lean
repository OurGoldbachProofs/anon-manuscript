import AlgebraicLifting.MixedVolume.VolumeTorusLaurent
import AlgebraicLifting.MixedVolume.Bernstein

/-! # Mixed volume after a modular power substitution

The rows use arbitrary finite index sets. A point over a coset is
counted with all its preimages. Taking a uniform bound on those
preimages leaves the original point count unchanged on averaging.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open AlgebraicLifting.Core MvPolynomial Finset
variable {ι K S T : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
  [DecidableEq K] [Fintype S] [Fintype T]

/-- Logarithmic rank is needed only at the points being counted. -/
theorem modularTorusFamily (P : ι → Poly ι) (U : ι → ι → ℕ)
    (e : ι → T → ι → ℕ) (s : ι → ι → ℕ) (v : ι → T → ι →₀ ℕ) (c : ι → T → K)
    (he : ∀ i t k, (∑ j, U j k * e i t j) ≡ s i k + v i t k [MOD Fintype.card K - 1])
    (hs : ∀ i t, c i t ≠ 0 → embed (v i t) ∈ (P i).body)
    (x : S → ι → Kˣ) (hx : Function.Injective x)
    (hz : ∀ l i, ∑ t, c i t * characterValue (e i t) (x l) = 0)
    (hr : ∀ z y : ι → Kˣ, ∀ l, x l = z * pullPower U y →
      (Matrix.of fun i j => ∑ t, c i t * characterValue (e i t) z *
        characterValue (v i t) y * (v i t j : K)).det ≠ 0) :
    TorusEstimate x U (mixedVolume (fun i => (P i).body)) := by
  apply torusEstimate_of_hits
  intro z
  let A := {p : (ι → Kˣ) × S // x p.2 = z * pullPower U p.1}
  let y (u : A) (j : ι) := (u.val.1 j : K)
  let d (i : ι) (t : T) := c i t * characterValue (e i t) z
  refine torusFamily P (fun i => sparseRow (v i) (d i)) (fun i =>
    sparseRow_mem _ _ _ (fun t ht => hs i t (left_ne_zero_of_mul ht)))
    y ?_ ?_ (fun u => sparseRow_nonsingular v d u.val.1
      (hr z u.val.1 u.val.2 u.property)) (fun u j => (u.val.1 j).ne_zero)
  · intro u w h
    have eq : u.val.1 = w.val.1 := funext fun j => Units.ext (congrFun h j)
    exact Subtype.ext (Prod.ext eq (hx (by rw [u.property, w.property, eq])))
  · intro u i
    have h := hz u.val.2 i
    rw [u.property, sparseRow_pullback U _ _ _ _ (he i)] at h
    exact (mul_eq_zero.mp h).resolve_left (character_ne _ _)

/-- A single pivot per row and zero logarithmic tail exponents certify
rank in every translate, with no rank condition on the power map. -/
theorem modularTorusBKK (P : ι → Poly ι)
    (E : ι → ι → ℕ) (F : ι → T → ι → ℕ) (c : ι → K) (r : ι → T → K)
    (hc : ∀ i, c i ≠ 0)
    (U : ι → ι → ℕ) (shift : ι → ι → ℕ) (a : ι → ι →₀ ℕ) (b : ι → T → ι →₀ ℕ)
    (hE : ∀ i k, (∑ j, U j k * E i j) ≡ shift i k + a i k [MOD Fintype.card K - 1])
    (hF : ∀ i t k, (∑ j, U j k * F i t j) ≡ shift i k + b i t k [MOD Fintype.card K - 1])
    (ha : (Matrix.of fun i j => (a i j : K)).det ≠ 0)
    (hb : ∀ i t j, (b i t j : K) = 0)
    (haP : ∀ i, embed (a i) ∈ (P i).body)
    (hbP : ∀ i t, r i t ≠ 0 → embed (b i t) ∈ (P i).body)
    (x : S → ι → Kˣ) (hx : Function.Injective x)
    (hz : ∀ l i, c i * characterValue (E i) (x l) +
      ∑ t, r i t * characterValue (F i t) (x l) = 0) :
    TorusEstimate x U (mixedVolume (fun i => (P i).body)) := by
  let e (i) (t : Option T) := Option.elim t (E i) (F i)
  let v (i) (t : Option T) := Option.elim t (a i) (b i)
  let d (i) (t : Option T) := Option.elim t (c i) (r i)
  refine modularTorusFamily P U e shift v d ?_ ?_ x hx ?_ ?_
  · intro i t
    cases t with
    | none => exact hE i
    | some t => exact hF i t
  · intro i t
    cases t with
    | none => exact fun _ => haP i
    | some t => exact hbP i t
  · intro l i
    rw [Fintype.sum_option]
    exact hz l i
  intro z y _ _
  let w := fun i => c i * characterValue (E i) z * characterValue (a i) y
  have hJ : (Matrix.of fun i j => ∑ t, d i t * characterValue (e i t) z *
      characterValue (v i t) y * (v i t j : K)) =
      Matrix.diagonal w * Matrix.of fun i j => (a i j : K) := by
    ext i j
    simp [Matrix.diagonal_mul, Fintype.sum_option, e, d, v, w, hb]
  rw [hJ, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (mul_ne_zero (hc i) (character_ne _ _)) (character_ne _ _)) ha

abbrev ModularZeros (E : ι → ι → ℕ) (F : ι → T → ι → ℕ) (c : ι → K) (r : ι → T → K) :=
  {x : ι → Kˣ // ∀ i, c i * characterValue (E i) x +
    ∑ t, r i t * characterValue (F i t) x = 0}

/-- Count the complete original zero set, including any original
singularities. All translate and quotient estimates use the same cap. -/
theorem modularTorusAll (P : ι → Poly ι)
    (E : ι → ι → ℕ) (F : ι → T → ι → ℕ) (c : ι → K) (r : ι → T → K)
    (hc : ∀ i, c i ≠ 0)
    (U : ι → ι → ℕ) (shift : ι → ι → ℕ) (a : ι → ι →₀ ℕ) (b : ι → T → ι →₀ ℕ)
    (hE : ∀ i k, (∑ j, U j k * E i j) ≡ shift i k + a i k [MOD Fintype.card K - 1])
    (hF : ∀ i t k, (∑ j, U j k * F i t j) ≡ shift i k + b i t k [MOD Fintype.card K - 1])
    (ha : (Matrix.of fun i j => (a i j : K)).det ≠ 0)
    (hb : ∀ i t j, (b i t j : K) = 0)
    (haP : ∀ i, embed (a i) ∈ (P i).body)
    (hbP : ∀ i t, r i t ≠ 0 → embed (b i t) ∈ (P i).body) :
    Finite (ModularZeros E F c r) ∧
      (Nat.card (ModularZeros E F c r) : ℝ) ≤ mixedVolume (fun i => (P i).body) ∧
      TorusEstimate (fun x : ModularZeros E F c r => x.val) U
        (mixedVolume (fun i => (P i).body)) := by
  have h := modularTorusBKK P E F c r hc U shift a b hE hF ha hb haP hbP
    (fun x : ModularZeros E F c r => x.val) Subtype.val_injective (fun x => x.property)
  exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card]; exact h.bound, h⟩

omit [Fintype K] [DecidableEq K]

/-- An identity on underlying points implements any nonnegative row shift. -/
def simpleShiftEquiv (a : ι → ι →₀ ℕ) (f : ι → MvPolynomial ι K) :
    SimpleTorusZeros (fun i => Core.term (a i) * f i) ≃ SimpleTorusZeros f where
  toFun x := ⟨⟨x.val.val, (simple_monomial_iff a f _ x.property).mp x.val.property⟩, x.property⟩
  invFun x := ⟨⟨x.val.val, (simple_monomial_iff a f _ x.property).mpr x.val.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Clearing denominators is a bijection on all simple torus zeros. -/
def laurentClearEquiv (P : ι → SignedPoly ι) (f : ι → LaurentRow ι K)
    (hs : ∀ i v, v ∈ (f i).support → embedZ v ∈ (P i).body) :
    LaurentSimpleZeros f ≃ SimpleTorusZeros (fun i => (f i).cleared (P i)) where
  toFun x := ⟨⟨fun i => (x.val i : K), (laurent_simple_iff P f hs x.val).mpr x.property⟩,
    fun i => (x.val i).ne_zero⟩
  invFun x :=
    let y := fun i => Units.mk0 (x.val.val i) (x.property i)
    ⟨y, (laurent_simple_iff P f hs y).mp x.val.property⟩
  left_inv _ := Subtype.ext (funext fun _ => Units.ext rfl)
  right_inv _ := rfl

/-- Laurent systems over arbitrary fields, with supports bounded by
integer polytopes anywhere in the lattice. -/
theorem laurentBKK (P : ι → SignedPoly ι) (f : ι → LaurentRow ι K)
    (hs : ∀ i v, v ∈ (f i).support → embedZ v ∈ (P i).body) :
    Finite (LaurentSimpleZeros f) ∧
      (Nat.card (LaurentSimpleZeros f) : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  have h := torusBKK (fun i => (P i).cleared) (fun i => (f i).cleared (P i))
    (fun i => LaurentRow.cleared_mem _ _ (hs i))
  have := h.1
  rw [Nat.card_congr (laurentClearEquiv P f hs), ← mixedVolume_clear]
  exact ⟨Finite.of_equiv _ (laurentClearEquiv P f hs).symm, h.2⟩

theorem laurentNewton (f : ι → LaurentRow ι K) (hn : ∀ i, (f i).support.Nonempty) :
    Finite (LaurentSimpleZeros f) ∧ (Nat.card (LaurentSimpleZeros f) : ℝ) ≤
      mixedVolume (fun i => convexHull ℝ (embedZ '' ((f i).support : Set (ι → ℤ)))) :=
  laurentBKK (fun i => ⟨(f i).support, hn i⟩) f
    (fun _ _ h => subset_convexHull ℝ _ (Set.mem_image_of_mem _ h))

end AlgebraicLifting.MixedVolume
