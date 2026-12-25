import ExactBezout.Frobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Frequency
open MvPolynomial
variable {ι K S : Type} [Field K] [Fintype ι] [DecidableEq ι]

section Counting
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G] [Fintype S]

def hits (x : S → G) (T : G → G) (z : G) :=
  Fintype.card {a : G × S // x a.2 = z * T a.1}

structure TranslateBounds (x : S → G) (T : G → G) (D : ℕ) : Prop where
  bound : Fintype.card S ≤ D
  cap : ∀ z, hits x T z ≤ D
  deficit : ∑ z, (D - hits x T z) = Fintype.card G * (D - Fintype.card S)
  rigid : Fintype.card S = D → ∀ z, hits x T z = D

/-- All translates are counted. Even a non-surjective parametrisation loses no
factor in the bound, and every translate must be extremal at equality. -/
theorem translateAverage (x : S → G) (T : G → G) (D : ℕ)
    (h : ∀ z, hits x T z ≤ D) : TranslateBounds x T D := by
  let f : G × S → G := fun a => x a.2 / T a.1
  have total : ∑ z, hits x T z = Fintype.card G * Fintype.card S := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro z _
    exact Fintype.card_congr (Equiv.subtypeEquivRight
      (fun a => (div_eq_iff_eq_mul (a := x a.2) (b := T a.1) (c := z)).symm))
  have lim : ∑ _z : G, D = Fintype.card G * D := by simp
  refine ⟨?_, h, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
    rw [← total, ← lim]
    exact Finset.sum_le_sum fun z _ => h z
  · rw [Finset.sum_tsub_distrib _ (fun z _ => h z), total, lim, Nat.mul_sub_left_distrib]
  intro eq z
  exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun z _ => h z)).mp
    (by rw [total, lim, eq]) z (Finset.mem_univ z)
end Counting

def characterValue (e : ι → ℕ) (x : ι → Kˣ) : K := ∏ j, (x j : K) ^ e j

omit [DecidableEq ι] in
theorem character_ne (e : ι → ℕ) (x : ι → Kˣ) : characterValue e x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (x i).ne_zero

def pullPower (U : ι → ι → ℕ) (y : ι → Kˣ) (j : ι) : Kˣ := ∏ k, y k ^ U j k

variable [Fintype K]

omit [DecidableEq ι] in
theorem pullCharacter (U : ι → ι → ℕ) (e s v : ι → ℕ) (z y : ι → Kˣ)
    (h : ∀ k, (∑ j, U j k * e j) ≡ s k + v k [MOD Fintype.card K - 1]) :
    characterValue e (z * pullPower U y) =
      characterValue e z * (characterValue s y * characterValue v y) := by
  simp only [characterValue, Pi.mul_apply, Units.val_mul, mul_pow, Finset.prod_mul_distrib]
  congr 1
  have hu (j : ι) : (pullPower U y j : K) = ∏ k, (y k : K) ^ U j k := by
    change Units.coeHom K (∏ k, y k ^ U j k) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ => Units.val_pow_eq_pow_val _ _
  simp only [hu, ← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  exact pow_eq_pow_of_modEq (h k) (FiniteField.pow_card_sub_one_eq_one _ (y k).ne_zero)

variable {B : Type} [Fintype B]

/-- Support congruences modulo the group order, with one arbitrary shift per row.
Neither the original exponents nor the pullback have a rank restriction. -/
theorem modularTorusBound [DecidableEq K] [Fintype S]
    (E : ι → ι → ℕ) (F : ι → B → ι → ℕ) (c : ι → K) (r : ι → B → K)
    (hc : ∀ i, c i ≠ 0)
    (U : ι → ι → ℕ) (shift : ι → ι → ℕ) (a : ι → ι →₀ ℕ) (b : ι → B → ι →₀ ℕ)
    (hE : ∀ i k, (∑ j, U j k * E i j) ≡ shift i k + a i k [MOD Fintype.card K - 1])
    (hF : ∀ i t k, (∑ j, U j k * F i t j) ≡ shift i k + b i t k [MOD Fintype.card K - 1])
    (ha : (Matrix.of fun i j => (a i j : K)).det ≠ 0)
    (hb : ∀ i t j, (b i t j : K) = 0)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (h₁ : ∀ i, Finsupp.weight w (a i) ≤ w i * d i)
    (h₂ : ∀ i t, Finsupp.weight w (b i t) ≤ w i * d i)
    (x : S → ι → Kˣ) (hx : Function.Injective x)
    (hz : ∀ l i, c i * characterValue (E i) (x l) +
      ∑ t, r i t * characterValue (F i t) (x l) = 0) :
    TranslateBounds x (pullPower U) (∏ i, d i) := by
  classical
  apply translateAverage x (pullPower U)
  intro z
  let R := {u : (ι → Kˣ) × S // x u.2 = z * pullPower U u.1}
  let y : R → ι → K := fun u j => (u.val.1 j : K)
  have hy : Function.Injective y := by
    intro u v huv
    have he : u.val.1 = v.val.1 := funext fun j => Units.ext (congrFun huv j)
    exact Subtype.ext (Prod.ext he (hx (by rw [u.property, v.property, he])))
  refine pivotFamily a b (fun i => c i * characterValue (E i) z)
    (fun i t => r i t * characterValue (F i t) z)
    (fun i => mul_ne_zero (hc i) (character_ne _ _)) ha hb w d hw h₁ h₂ y hy
    (fun u j => (u.val.1 j).ne_zero) ?_
  intro u i
  have h := hz u.val.2 i
  rw [u.property] at h
  have key (e : ι → ℕ) (v : ι →₀ ℕ) (l : K)
      (he : ∀ k, (∑ j, U j k * e j) ≡ shift i k + v k [MOD Fintype.card K - 1]) :
      l * characterValue e (z * pullPower U u.val.1) =
      characterValue (shift i) u.val.1 *
        eval (y u) (monomial v (l * characterValue e z)) := by
    rw [pullCharacter U e (shift i) v _ _ he, eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    change l * (_ * (_ * characterValue v u.val.1)) =
      _ * (_ * characterValue v u.val.1)
    ring
  rw [key _ _ _ (hE i), Finset.sum_congr rfl (fun t _ => key _ _ (r i t) (hF i t)),
    ← Finset.mul_sum, ← mul_add] at h
  rw [pivotSystem, map_add, map_sum]
  exact (mul_eq_zero.mp h).resolve_left (character_ne _ _)

#print axioms translateAverage
#print axioms modularTorusBound
end Universal.Frequency
