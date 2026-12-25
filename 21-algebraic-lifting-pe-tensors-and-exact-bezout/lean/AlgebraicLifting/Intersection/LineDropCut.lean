import AlgebraicLifting.Intersection.FaceBasic
import AlgebraicLifting.MixedVolume.LocalSharp

/-! # Loss of an endpoint after restricting to a coordinate line

If the top or bottom row of the coefficient rectangle vanishes at
a torus point on the line, the restricted polynomial loses at least
one degree after removing a power of the invertible coordinate.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Drop
open MvPolynomial MixedVolume Finset

abbrev Bivar (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Exponent := Fin 2 →₀ ℕ

variable {K : Type} [Field K]

def horizontal (p : Bivar K) (t : ℕ) : Bivar K :=
  ∑ e ∈ p.support with e 1 = t, monomial e (p.coeff e)

theorem expand (e : Exponent) (c : K) :
    monomial e c = C c * (X 0 ^ e 0 * X 1 ^ e 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

theorem horizontal_eval (p : Bivar K) (t : ℕ) (x : Fin 2 → K) :
    eval x (horizontal p t) =
      (∑ e ∈ p.support with e 1 = t, p.coeff e * x 0 ^ e 0) * x 1 ^ t := by
  rw [horizontal,map_sum,sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [expand,map_mul,map_mul,map_pow,map_pow,eval_X,eval_X,eval_C,
    (mem_filter.mp he).2,mul_assoc]

def cut (p : Bivar K) (t r : ℕ) (a : K) : Bivar K :=
  ∑ e ∈ p.support with e 1 ≠ t, C (p.coeff e * a ^ e 0) * X 1 ^ (e 1 - r)

theorem cut_degree (p : Bivar K) (a : K) {D t r : ℕ}
    (ht : t = 0 ∧ r = 1 ∨ t = D ∧ r = 0)
    (hd : ∀ e ∈ p.support, e 1 ≤ D) :
    (cut p t r a).totalDegree ≤ D-1 := by
  unfold cut
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro e he
  obtain ⟨he,he'⟩ := mem_filter.mp he
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,totalDegree_X_pow]
  have := hd e he
  omega

theorem cut_relation (p : Bivar K) (x : Fin 2 → K) {t r : ℕ}
    (ht : t = 0 ∧ r = 1 ∨ r = 0) (hx : x 1 ≠ 0) (he : eval x (horizontal p t) = 0) :
    p - X 1 ^ r * cut p t r (x 0) ∈ Ideal.span {X 0 - C (x 0)} := by
  let I : Ideal (Bivar K) := Ideal.span {X 0 - C (x 0)}
  let φ := Ideal.Quotient.mk I
  have hφ : φ (X 0) = φ (C (x 0)) := Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
  rw [horizontal_eval] at he
  have hz := (mul_eq_zero.mp he).resolve_right (pow_ne_zero t hx)
  have h : φ (horizontal p t) = 0 := by
    have h' : φ (horizontal p t) =
        φ (C (∑ e ∈ p.support with e 1 = t, p.coeff e * x 0 ^ e 0) * X 1 ^ t) := by
      rw [horizontal,map_sum,map_mul, map_sum, map_sum, sum_mul]
      refine sum_congr rfl fun e he => ?_
      rw [expand]
      simp only [map_mul,map_pow,hφ,(mem_filter.mp he).2,mul_assoc]
    rw [h',hz,map_zero,zero_mul,map_zero]
  apply Ideal.Quotient.eq.mp
  change φ p = φ _
  conv_lhs => rw [p.as_sum, ← sum_filter_add_sum_filter_not p.support (fun e => e 1 = t)]
  change φ (horizontal p t + _) = _
  rw [map_add,h,zero_add,map_sum,cut,mul_sum,map_sum]
  refine sum_congr rfl fun e he => ?_
  have hne := (mem_filter.mp he).2
  have hle : r ≤ e 1 := by omega
  rw [expand]
  simp only [map_mul,map_pow,hφ]
  have eq : φ (X 1) ^ e 1 = φ (X 1) ^ r * φ (X 1) ^ (e 1-r) := by
    rw [← pow_add,Nat.add_sub_of_le hle]
  rw [eq]
  ring

end AlgebraicLifting.Intersection.Drop
