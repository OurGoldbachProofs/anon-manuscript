import AlgebraicLifting.OddTensor.Transitive

/-!
Linear independence of the diagonal parameters descends through Frobenius.
Reading a coefficient in the independent first-slot vectors then forces
proportionality of the corresponding tails.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open Finset MvPolynomial
variable {I A K : Type} [Field K] [Fintype I] {d m p e : ℕ}

/-- Frobenius preserves any relation. Thus independence of the scaled
Frobenius images implies independence before applying Frobenius. -/
theorem independent_before_frobenius [Fact p.Prime] [CharP K p]
    {t v : I → A → K} {c : I → K} (hm : m = p ^ e)
    (ht : LinearIndependent K t) (hc : ∀ i, c i ≠ 0)
    (he : ∀ i a, t i a = c i * v i a ^ m) : LinearIndependent K v := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h : ∑ j, (g j ^ m / c j) • t j = 0 := by
    funext a
    have hga : ∑ j, g j * v j a = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg a
    have hpow : (∑ j, g j * v j a) ^ m = ∑ j, (g j * v j a) ^ m := by
      rw [hm, sum_pow_char_pow]
    have hm' : m ≠ 0 := by rw [hm]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [Finset.sum_apply, Pi.zero_apply, ← zero_pow hm', ← hga, hpow]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, he, ← mul_assoc, div_mul_cancel₀ _ (hc j), mul_pow]
  have hi := Fintype.linearIndependent_iff.mp ht _ h i
  by_contra hn
  exact div_ne_zero (pow_ne_zero _ hn) (hc i) hi

theorem homogeneous_eval_sum (P : MvPolynomial A K) (hp : P.IsHomogeneous 1)
    (g : I → K) (t : I → A → K) :
    eval (∑ i, g i • t i) P = ∑ i, g i * eval (t i) P := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X] at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    simp
  | zero => simp
  | add P Q _ _ hP hQ => simp only [map_add, hP, hQ, mul_add, sum_add_distrib]
  | smul c P _ h =>
    simp only [smul_eq_C_mul, map_mul, eval_C, h, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Minors of the coefficient matrix vanish, since every column is proportional
to the same vector and the first-slot vectors are independent. -/
theorem coefficient_minors {v : I → A → K} (hv : LinearIndependent K v)
    {B : Type} (c : I → B → K) (w : A → K) (s : B → K)
    (h : ∀ b, (∑ i, c i b • v i) = s b • w) (i : I) (b b' : B) :
    s b' * c i b = s b * c i b' := by
  have he : (fun j => s b' * c j b) = (fun j => s b * c j b') := by
    apply hv.fintypeLinearCombination_injective
    simp only [Fintype.linearCombination_apply, mul_smul, ← Finset.smul_sum, h]
    exact smul_comm _ _ _
  exact congrFun he i

theorem tensor_tail_minors {v : I → A → K} (hv : LinearIndependent K v)
    {w : A → K} {u : I → K} {C₀ : K} (hc : C₀ ≠ 0)
    (h : ∀ a : Fin (d+1) → A,
      (∑ i, u i * ∏ j, v i (a j)) = C₀ * ∏ j, w (a j))
    {i : I} (hi : u i ≠ 0) (b b' : Fin d → A) :
    (∏ j, w (b' j)) * (∏ j, v i (b j)) = (∏ j, w (b j)) * ∏ j, v i (b' j) := by
  let c := fun k (x : Fin d → A) => u k * ∏ j, v k (x j)
  let s := fun x : Fin d → A => C₀ * ∏ j, w (x j)
  have he (x : Fin d → A) : ∑ k, c k x • v k = s x • w := by
    funext y
    have h' := h (Fin.cons y x)
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, s]
    simpa only [mul_assoc, mul_comm (v _ y), mul_comm (w y)] using h'
  have h' := coefficient_minors hv c w s he i b b'
  apply mul_left_cancel₀ (mul_ne_zero hc hi)
  simpa only [s, c, mul_mul_mul_comm C₀ _ (u i)] using h'

/-- Two nonzero pure powers of positive degree with proportional coefficients
have proportional underlying vectors over the original field. -/
theorem line_of_proportional_tails {w v : A → K} (hw : w ≠ 0) (hv : v ≠ 0)
    (h : ∀ b b' : Fin (d+1) → A,
      (∏ j, w (b' j)) * (∏ j, v (b j)) = (∏ j, w (b j)) * ∏ j, v (b' j)) :
    ∃ a₀ : K, w = a₀ • v := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h'
    exact hw (funext h')
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h'
    exact hv (funext h')
  refine ⟨(w k ^ (d+1) * v j ^ d) / (w j ^ d * v k ^ (d+1)), funext fun l => ?_⟩
  have he := h (fun _ => k) (Fin.cons l (fun _ => j))
  simp only [prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ] at he
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (pow_ne_zero _ hj) (pow_ne_zero _ hk))]
  linear_combination he

end AlgebraicLifting.OddTensor
