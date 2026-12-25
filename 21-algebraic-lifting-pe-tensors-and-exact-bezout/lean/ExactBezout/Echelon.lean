import ExactBezout.Cosets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Frequency
open MvPolynomial
variable {ι K S B L : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype B]
  [LinearOrder L]

/-- Strict off-block changes preserve the determinant of an upper block triangular matrix. -/
theorem preserveBlocks (g : ι → L) (P M : Matrix ι ι K)
    (hp : P.BlockTriangular g) (he : ∀ i j, g j ≤ g i → M i j = P i j) :
    M.det = P.det := by
  classical
  have hm : M.BlockTriangular g := fun i j h => (he i j h.le).trans (hp h)
  rw [hm.det, hp.det]
  apply Finset.prod_congr rfl
  intro k _
  have hk : M.toSquareBlock g k = P.toSquareBlock g k := by
    ext i j
    exact he i.val j.val (by rw [i.property, j.property])
  rw [hk]

/-- A pivot may differentiate into its own and later blocks. A tail may
differentiate into any strictly later block. The order may be reversed. -/
theorem blockPivot [Fintype S] (g : ι → L) (a : ι → ι →₀ ℕ) (b : ι → B → ι →₀ ℕ)
    (c : ι → K) (r : ι → B → K) (hc : ∀ i, c i ≠ 0)
    (ha : (Matrix.of fun i j => (a i j : K)).det ≠ 0)
    (ht : ∀ ⦃i j⦄, g j < g i → (a i j : K) = 0)
    (hb : ∀ i t j, g j ≤ g i → (b i t j : K) = 0)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (h₁ : ∀ i, Finsupp.weight w (a i) ≤ w i * d i)
    (h₂ : ∀ i t, Finsupp.weight w (b i t) ≤ w i * d i)
    (x : S → ι → K) (hx : Function.Injective x) (hn : ∀ s j, x s j ≠ 0)
    (hz : ∀ s i, eval (x s) (pivotSystem a b c r i) = 0) :
    Fintype.card S ≤ ∏ i, d i := by
  refine weightedFamilyBound _ w d hw ?_ x hx hz ?_
  · intro i
    apply Finset.sup_le
    intro e he
    rcases Finset.mem_union.mp (support_add he) with h|h
    · have he' := Finset.mem_singleton.mp (support_monomial_subset h)
      exact he'.symm ▸ h₁ i
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp (support_sum h)
    have he' := Finset.mem_singleton.mp (support_monomial_subset ht)
    exact he'.symm ▸ h₂ i t
  intro s
  let J := Matrix.of fun i j => eval (x s) (pderiv j (pivotSystem a b c r i))
  let v := fun i => eval (x s) (monomial (a i) (c i))
  let P := Matrix.diagonal v * Matrix.of (fun i j => (a i j : K))
  have hp : P.BlockTriangular g := by
    intro i j hij
    simp only [P, Matrix.diagonal_mul, Matrix.of_apply, ht hij, mul_zero]
  have hJ : (J * Matrix.diagonal (x s)).det = P.det := by
    refine preserveBlocks g P _ hp ?_
    intro i j hij
    rw [Matrix.mul_diagonal, show P i j = v i * (a i j : K) by
      simp only [P, Matrix.diagonal_mul, Matrix.of_apply]]
    change eval (x s) _ * x s j = eval (x s) _ * (a i j : K)
    rw [← show eval (x s) (X j) = x s j from eval_X j, ← map_mul]
    simp only [pivotSystem, map_add, map_sum, add_mul, Finset.sum_mul,
      logDerivative, fun t => hb i t j hij, mul_zero, map_zero, Finset.sum_const_zero, add_zero, eval_monomial]
    ring
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    simp only [v, eval_monomial, Finsupp.prod]
    exact mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn s j))
  have hd : (J * Matrix.diagonal (x s)).det ≠ 0 := by
    rw [hJ]
    unfold P
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hv i) ha
  rw [Matrix.det_mul] at hd
  exact left_ne_zero_of_mul hd

variable [Fintype K]

theorem modularBlock [DecidableEq K] [Fintype S]
    (g : ι → L) (E : ι → ι → ℕ) (F : ι → B → ι → ℕ) (c : ι → K) (r : ι → B → K)
    (hc : ∀ i, c i ≠ 0)
    (U : ι → ι → ℕ) (shift : ι → ι → ℕ) (a : ι → ι →₀ ℕ) (b : ι → B → ι →₀ ℕ)
    (hE : ∀ i k, (∑ j, U j k * E i j) ≡ shift i k + a i k [MOD Fintype.card K - 1])
    (hF : ∀ i t k, (∑ j, U j k * F i t j) ≡ shift i k + b i t k [MOD Fintype.card K - 1])
    (ha : (Matrix.of fun i j => (a i j : K)).det ≠ 0)
    (ht : ∀ ⦃i j⦄, g j < g i → (a i j : K) = 0)
    (hb : ∀ i t j, g j ≤ g i → (b i t j : K) = 0)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (h₁ : ∀ i, Finsupp.weight w (a i) ≤ w i * d i)
    (h₂ : ∀ i t, Finsupp.weight w (b i t) ≤ w i * d i)
    (x : S → ι → Kˣ) (hx : Function.Injective x)
    (hz : ∀ l i, c i * characterValue (E i) (x l) +
      ∑ t, r i t * characterValue (F i t) (x l) = 0) :
    Universal.Spec.Spectrum x (Universal.Spec.powerHom U)
      ((∏ i, d i) / Universal.Spec.index (Universal.Spec.powerHom (K := K) U)) := by
  apply Universal.Spec.modularSpectrum x U (D := ∏ i, d i)
  classical
  apply translateAverage x (pullPower U)
  intro z
  let R := {u : (ι → Kˣ) × S // x u.2 = z * pullPower U u.1}
  let y : R → ι → K := fun u j => (u.val.1 j : K)
  have hy : Function.Injective y := by
    intro u v huv
    have he : u.val.1 = v.val.1 := funext fun j => Units.ext (congrFun huv j)
    exact Subtype.ext (Prod.ext he (hx (by rw [u.property, v.property, he])))
  refine blockPivot g a b (fun i => c i * characterValue (E i) z)
    (fun i t => r i t * characterValue (F i t) z)
    (fun i => mul_ne_zero (hc i) (character_ne _ _)) ha ht hb w d hw h₁ h₂ y hy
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

end Universal.Frequency
