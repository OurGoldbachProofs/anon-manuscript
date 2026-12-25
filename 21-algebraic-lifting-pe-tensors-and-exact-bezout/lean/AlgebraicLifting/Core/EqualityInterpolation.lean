import AlgebraicLifting.Core.EqualityFamily
import AlgebraicLifting.Core.Torus

/-! Interpolation on every label of the power map by ordinary monomials. -/

noncomputable section
namespace AlgebraicLifting.Core.Equality
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {h : ℕ}

theorem card_cast (K : Type) [Field K] [Fintype K] : (Fintype.card K : K) = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨n, _, hn⟩ := FiniteField.card K p
  rw [hn, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow n.ne_zero]

theorem divisor_cast (hh : h ∣ Fintype.card K - 1) : (h : K) ≠ 0 := by
  intro hzero
  have hn : ((Fintype.card K - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (Fintype.card_pos (α := K)), card_cast, Nat.cast_one]
    simp
  obtain ⟨d, hd⟩ := hh
  exact hn (by rw [hd, Nat.cast_mul, hzero, zero_mul])

theorem tag_injective {a b : Tag K h} (he : (a.val : K) = (b.val : K)) : a = b :=
  Subtype.ext (Units.ext he)

theorem orthogonal (hh : h ∣ Fintype.card K - 1) (a b : Tag K h) :
    (∑ i : Fin h, (h : K)⁻¹ * ((b.val : K) / (a.val : K)) ^ i.val) =
      if a = b then 1 else 0 := by
  rw [← Finset.mul_sum]
  by_cases he : a = b
  · simp [he, divisor_cast hh]
  rw [ite_eq_right he]
  have hz := geom_sum_mul ((b.val : K) / (a.val : K)) h
  rw [div_pow, tag_pow hh, tag_pow hh, div_one, sub_self, Finset.sum_range] at hz
  have hn : (b.val : K) / (a.val : K) ≠ 1 :=
    fun e => he (tag_injective ((div_eq_one_iff_eq a.val.ne_zero).mp e).symm)
  rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn), mul_zero]

variable {ι : Type} [Fintype ι]

def weight (a : ι → Tag K h) (v : ι → Fin h) : K :=
  ∏ i, (h : K)⁻¹ * ((a i).val : K)⁻¹ ^ (v i).val

def frequency (K : Type) [Fintype K] (v : ι → Fin h) (i : ι) := step K h * (v i).val

variable [DecidableEq ι]

theorem indicator (hh : h ∣ Fintype.card K - 1) (x : ι → Kˣ) (a : ι → Tag K h) :
    (∑ v, weight a v * characterValue (frequency K v) x) =
      if a = labels h x then 1 else 0 := by
  have hprod :
      (∏ i, ∑ l : Fin h, (h : K)⁻¹ * (((π h (x i)).val : K) / ((a i).val : K)) ^ l.val) =
      if a = labels h x then 1 else 0 := by
    simp only [orthogonal hh, Fintype.prod_ite_zero, Finset.prod_const_one, labels,
      funext_iff, Function.comp_apply]
  rw [← hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight, characterValue, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : ((π h (x i)).val : K) = (x i : K) ^ step K h := Units.val_pow_eq_pow_val _ _
  rw [hp, frequency, pow_mul, div_pow, inv_pow]
  ring

def coefficient (f : (ι → Tag K h) → K) (v : ι → Fin h) : K :=
  ∑ a, f a * weight a v

theorem interpolate (hh : h ∣ Fintype.card K - 1) (x : ι → Kˣ)
    (f : (ι → Tag K h) → K) :
    (∑ v, coefficient f v * characterValue (frequency K v) x) = f (labels h x) := by
  simp only [coefficient, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, indicator hh, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

def offset (q : ℕ) : Option ι → ι → ℕ
  | none => 0
  | some j => fun i => if j = i then q else 0

theorem offset_none {L : Type} [Field L] (q : ℕ) (x : ι → Lˣ) :
    characterValue (offset q none) x = 1 := by simp [offset, characterValue]

theorem offset_some {L : Type} [Field L] (q : ℕ) (x : ι → Lˣ) (j : ι) :
    characterValue (offset q (some j)) x = (x j : L) ^ q := by
  simp [offset, characterValue]

abbrev Tail (ι : Type) (h : ℕ) := Option ι × (ι → Fin h)

def support (K : Type) [Fintype K] (q : ℕ) (u : Tail ι h) :=
  frequency K u.2 + offset q u.1

theorem shifted_interpolate (hh : h ∣ Fintype.card K - 1) (x : ι → Kˣ)
    (f : Option ι → (ι → Tag K h) → K) (q : ℕ) :
    (∑ u : Tail ι h, coefficient (f u.1) u.2 * characterValue (support K q u) x) =
    f none (labels h x) + ∑ j, f (some j) (labels h x) * (x j : K) ^ q := by
  have he (u : Tail ι h) : characterValue (support K q u) x =
      characterValue (frequency K u.2) x * characterValue (offset q u.1) x := by
    simp only [support, characterValue, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [Fintype.sum_prod_type]
  simp only [he, ← mul_assoc, ← Finset.sum_mul, interpolate hh, Fintype.sum_option,
    offset_none, offset_some, mul_one]

end AlgebraicLifting.Core.Equality
