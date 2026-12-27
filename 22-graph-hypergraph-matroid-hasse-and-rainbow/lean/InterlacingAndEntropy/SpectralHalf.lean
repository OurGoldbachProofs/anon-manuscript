module

public import InterlacingAndEntropy.SpectralRayleigh
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

theorem eigenpair (hA : A.IsHermitian) (i : Fin (Fintype.card V)) :
    ∃ x : V → ℝ, x ≠ 0 ∧ A *ᵥ x = hA.eigenvalues₀ i • x := by
  let h := isSymmetric_toEuclideanLin_iff.mpr hA
  let u := (h.eigenvectorBasis finrank_euclideanSpace) i
  refine ⟨u.ofLp, (ofLp_eq_zero 2).ne.mpr
    (h.hasEigenvector_eigenvectorBasis finrank_euclideanSpace i).2, ?_⟩
  exact congrArg (WithLp.ofLp (p := 2))
    (h.apply_eigenvectorBasis finrank_euclideanSpace i)

theorem trace_sorted (hA : A.IsHermitian) : A.trace = ∑ i, hA.eigenvalues₀ i := by
  rw [hA.trace_eq_sum_eigenvalues]
  let u : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact u.symm.sum_comp hA.eigenvalues₀

theorem row_bound (hA : A.IsHermitian) (k : Fin (Fintype.card V)) :
    ∃ i, |hA.eigenvalues₀ k| ≤ ∑ j, |A i j| := by
  obtain ⟨x, hx, he⟩ := eigenpair hA k
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  obtain ⟨i, _, hm⟩ := univ.exists_max_image (fun v => |x v|) ⟨u, mem_univ _⟩
  have hi : 0 < |x i| := (abs_pos.mpr hu).trans_le (hm u (mem_univ _))
  refine ⟨i, le_of_mul_le_mul_right ?_ hi⟩
  calc
    _ = |(A *ᵥ x) i| := by rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ j, |A i j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm j hj) (abs_nonneg _)

theorem scalar_square (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (h2 : A ^ 2 = a • (1 : Matrix V V ℝ)) (i : Fin (Fintype.card V)) :
    hA.eigenvalues₀ i = Real.sqrt a ∨ hA.eigenvalues₀ i = -Real.sqrt a := by
  obtain ⟨x, hx, he⟩ := eigenpair hA i
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [Real.sq_sqrt ha]
  apply smul_left_injective ℝ hx
  change hA.eigenvalues₀ i ^ 2 • x = a • x
  rw [sq, ← smul_smul, ← he, ← mulVec_smul, ← he, mulVec_mulVec, ← sq, h2,
    smul_mulVec, one_mulVec]

theorem balanced (hA : A.IsHermitian) {a : ℝ} (ha : 0 < a)
    (h2 : A ^ 2 = a • (1 : Matrix V V ℝ)) (ht : A.trace = 0) :
    2 * #{i | hA.eigenvalues₀ i = Real.sqrt a} = Fintype.card V ∧
    2 * #{i | hA.eigenvalues₀ i = -Real.sqrt a} = Fintype.card V := by
  let p := fun i => hA.eigenvalues₀ i = Real.sqrt a
  let s := univ.filter p
  let t := univ.filter (fun i => ¬p i)
  have hpos := Real.sqrt_pos.mpr ha
  have ht' (i) : ¬ p i ↔ hA.eigenvalues₀ i = -Real.sqrt a := by
    refine ⟨(scalar_square hA ha.le h2 i).resolve_left, ?_⟩
    intro hm he
    unfold p at he
    linarith
  have te : t = univ.filter (fun i => hA.eigenvalues₀ i = -Real.sqrt a) := by
    ext i
    simp only [t, mem_filter, ht']
  have hs : ∑ i ∈ s, hA.eigenvalues₀ i = (#s : ℝ) * Real.sqrt a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => (mem_filter.mp hi).2
  have hn : ∑ i ∈ t, hA.eigenvalues₀ i = (#t : ℝ) * -Real.sqrt a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => (ht' i).mp (mem_filter.mp hi).2
  rw [trace_sorted hA, ← sum_filter_add_sum_filter_not univ p, hs, hn] at ht
  have hst : #s = #t := by
    have he : (#s : ℝ) = #t := mul_right_cancel₀ hpos.ne' (by linarith only [ht])
    exact_mod_cast he
  have hc : #s + #t = Fintype.card V := by
    exact (card_filter_add_card_filter_not p).trans (card_univ.trans (Fintype.card_fin _))
  rw [← te]
  change 2 * #s = _ ∧ 2 * #t = _
  omega

/-- Over half of the indices force a large row sum in the compression. -/
theorem half_rows (hA : A.IsHermitian) {a : ℝ} (ha : 0 < a)
    (h2 : A ^ 2 = a • (1 : Matrix V V ℝ)) (ht : A.trace = 0)
    (e : W ↪ V) (h : Fintype.card V < 2 * Fintype.card W) :
    ∃ i, Real.sqrt a ≤ ∑ j, |A (e i) (e j)| := by
  let i : Fin (Fintype.card W) := ⟨0, by omega⟩
  have hn := Fintype.card_le_of_injective e e.injective
  let k : Fin (Fintype.card V) := ⟨i.val + (Fintype.card V - Fintype.card W), by
    dsimp [i]; omega⟩
  have hlow : Real.sqrt a ≤ hA.eigenvalues₀ k := by
    by_contra! hl
    have hb := (balanced hA ha h2 ht).1
    have hsub : univ.filter (fun j => hA.eigenvalues₀ j = Real.sqrt a) ⊆ Iio k := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! he
      exact (hA.eigenvalues₀_antitone he).trans_lt hl |>.ne (mem_filter.mp hj).2
    have hc := card_le_card hsub
    rw [Fin.card_Iio] at hc
    dsimp [k, i] at hc
    omega
  obtain ⟨v, hv⟩ := row_bound (hA.submatrix e) i
  exact ⟨v, hlow.trans (((interlacing hA e i).1).trans ((le_abs_self _).trans hv))⟩

omit [DecidableEq V] in
theorem signed_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : ∀ i j, |A i j| ≤ if G.Adj i j then 1 else 0) (i : V) :
    ∑ j, |A i j| ≤ (G.degree i : ℝ) := by
  refine (sum_le_sum fun j _ => hw i j).trans ?_
  rw [← sum_filter, ← G.neighborFinset_eq_filter]
  simp

theorem signed_eigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (hA : A.IsHermitian) (hw : ∀ i j, |A i j| ≤ if G.Adj i j then 1 else 0)
    (k : Fin (Fintype.card V)) : |hA.eigenvalues₀ k| ≤ G.maxDegree := by
  obtain ⟨i, hi⟩ := row_bound hA k
  exact hi.trans ((signed_degree G hw i).trans (by exact_mod_cast G.degree_le_maxDegree i))

/-- Huang's degree argument for traceless symmetric matrices squaring to a scalar. -/
theorem half_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hA : A.IsHermitian) (hw : ∀ i j, |A i j| ≤ if G.Adj i j then 1 else 0)
    {a : ℝ} (ha : 0 < a) (h2 : A ^ 2 = a • (1 : Matrix V V ℝ)) (ht : A.trace = 0)
    (s : Finset V) (h : Fintype.card V < 2 * #s) :
    Real.sqrt a ≤ (G.induce (s : Set V)).maxDegree := by
  let e : ↥s ↪ V := Function.Embedding.subtype (· ∈ s)
  obtain ⟨i, hi⟩ := half_rows hA ha h2 ht e (by rwa [Fintype.card_coe])
  have hw' : ∀ i j, |A.submatrix e e i j| ≤
      if (G.induce (s : Set V)).Adj i j then 1 else 0 := fun i j => hw (e i) (e j)
  refine hi.trans ((signed_degree _ hw' i).trans ?_)
  exact_mod_cast (G.induce (s : Set V)).degree_le_maxDegree i

end InterlacingAndEntropy.Spectral
