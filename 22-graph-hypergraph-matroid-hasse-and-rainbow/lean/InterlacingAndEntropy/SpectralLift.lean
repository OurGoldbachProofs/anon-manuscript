module

public import InterlacingAndEntropy.MatchingSigning
public import InterlacingAndEntropy.SpectralTwist
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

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

open InterlacingAndEntropy.Matching

/-- A unit triangular shear separates the old and new factors. -/
theorem double_charpoly (P N : Matrix V V ℝ) :
    (fromBlocks P N N P).charpoly = (P+N).charpoly * (P-N).charpoly := by
  let T := fromBlocks (1 : Matrix V V ℝ) 0 1 (1 : Matrix V V ℝ)
  rw [← charpoly_fromBlocks_zero₂₁ _ N]
  apply charpoly_eq_of_mul_eq_mul (P := T)
  · simp [T]
  · simp [T, fromBlocks_multiply, add_comm]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.edgeSet → Bool)

/-- False edges preserve sheets and true edges swap them. -/
def edgeLayer (b : Bool) : Matrix V V ℝ := Matrix.of fun i j =>
  if h : G.Adj i j then
    if s ⟨s(i,j), (SimpleGraph.mem_edgeSet G).mpr h⟩ = b then 1 else 0
  else 0

omit [Fintype V] [DecidableEq V] in
theorem layer_adj (b : Bool) : (edgeLayer G s b).IsAdjMatrix where
  zero_or_one i j := by
    simp only [edgeLayer, of_apply]
    split <;> [split; skip] <;> simp
  symm := by
    apply IsSymm.ext
    intro i j
    by_cases h : G.Adj i j
    · have he : (⟨s(j,i), (SimpleGraph.mem_edgeSet G).mpr h.symm⟩ : G.edgeSet) =
          ⟨s(i,j), (SimpleGraph.mem_edgeSet G).mpr h⟩ := Subtype.ext Sym2.eq_swap
      simp only [edgeLayer, of_apply, dite_eq_left h.symm, dite_eq_left h, he]
    · have h' : ¬G.Adj j i := mt SimpleGraph.Adj.symm h
      simp [edgeLayer, h, h']
  apply_diag i := by simp [edgeLayer]

omit [Fintype V] [DecidableEq V] in
theorem layer_sum : edgeLayer G s false + edgeLayer G s true = G.adjMatrix ℝ := by
  ext i j
  simp only [Matrix.add_apply, edgeLayer, of_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j
  · cases hs : s ⟨s(i,j), (SimpleGraph.mem_edgeSet G).mpr h⟩ <;> simp [h, hs]
  · simp [h]

omit [Fintype V] [DecidableEq V] in
theorem layer_sub : edgeLayer G s false - edgeLayer G s true = signed G s := by
  ext i j
  simp only [Matrix.sub_apply, edgeLayer, of_apply, signed]
  by_cases h : G.Adj i j
  · cases hs : s ⟨s(i,j), (SimpleGraph.mem_edgeSet G).mpr h⟩ <;> simp [h, hs]
  · simp [h]

omit [Fintype V] [DecidableEq V] in
theorem signed_weight (i j : V) :
    |signed (R := ℝ) G s i j| = if G.Adj i j then 1 else 0 := by
  by_cases h : G.Adj i j
  · rw [signed_edge G s h, ite_eq_left h]
    split <;> simp
  · simp [signed, h]

omit [Fintype V] [DecidableEq V] in
theorem signed_symmetric : (signed (R := ℝ) G s).IsHermitian := by
  rw [← layer_sub]
  exact (layer_adj G s false).isHermitian.sub (layer_adj G s true).isHermitian

omit [Fintype V] [DecidableEq V] in
theorem double_adj {P N : Matrix V V ℝ} (hP : P.IsAdjMatrix) (hN : N.IsAdjMatrix) :
    (fromBlocks P N N P).IsAdjMatrix where
  zero_or_one := by
    rintro (i | i) (j | j) <;> first | exact hP.zero_or_one i j | exact hN.zero_or_one i j
  symm := by
    apply IsSymm.ext
    rintro (i | i) (j | j) <;> first | exact hP.symm.apply i j | exact hN.symm.apply i j
  apply_diag := by rintro (i | i) <;> exact hP.apply_diag i

abbrev twoLift := (double_adj (layer_adj G s false) (layer_adj G s true)).toGraph

theorem lift_charpoly :
    ((twoLift G s).adjMatrix ℝ).charpoly =
      (G.adjMatrix ℝ).charpoly * (signed (R := ℝ) G s).charpoly := by
  rw [IsAdjMatrix.adjMatrix_toGraph_eq, double_charpoly, layer_sum, layer_sub]

omit [Fintype V] [DecidableEq V] in
theorem lift_bipartite (hg : G.IsBipartite) : (twoLift G s).IsBipartite := by
  obtain ⟨c⟩ := hg
  have h (b : Bool) (i j : V) (he : edgeLayer G s b i j = 1) : c i ≠ c j := by
    apply c.valid
    by_contra ha
    simp [edgeLayer, ha] at he
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim c c) ?_⟩
  rintro (i | i) (j | j) hij <;> first | exact h false i j hij | exact h true i j hij

theorem bipartite_charpoly (hg : G.IsBipartite) :
    (-(signed (R := ℝ) G s)).charpoly = (signed (R := ℝ) G s).charpoly := by
  obtain ⟨c⟩ := hg
  let t := fun x => if c x = 0 then (1 : ℝ) else -1
  have ht (i j : V) (h : G.Adj i j) : t j = -t i := by
    have hne := c.valid h
    unfold t
    split <;> split <;> first | omega | simp
  have hc := diagonal_twist G (signed_weight G s) t ht
  symm
  apply charpoly_eq_of_mul_eq_mul (P := diagonal t)
  · rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => by unfold t; split <;> simp
  · rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hc

theorem bipartite_new_spectrum (hg : G.IsBipartite) (x : ℝ) :
    -x ∈ spectrum ℝ (signed (R := ℝ) G s) ↔ x ∈ spectrum ℝ (signed (R := ℝ) G s) := by
  have hn : -x ∈ spectrum ℝ (signed (R := ℝ) G s) ↔ x ∈ spectrum ℝ (-signed (R := ℝ) G s) := by
    rw [spectrum.mem_iff, spectrum.mem_iff, map_neg, sub_neg_eq_add,
      ← IsUnit.neg_iff (_ + _), neg_add, sub_eq_add_neg]
  rw [hn, mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    bipartite_charpoly G s hg]

theorem bipartite_new_abs (hg : G.IsBipartite) (b : ℝ)
    (hb : ∀ x ∈ spectrum ℝ (signed (R := ℝ) G s), x ≤ b) :
    ∀ x ∈ spectrum ℝ (signed (R := ℝ) G s), |x| ≤ b :=
  fun x hx => abs_le.mpr ⟨neg_le.mp (hb _ ((bipartite_new_spectrum G s hg x).mpr hx)), hb x hx⟩

omit [DecidableEq V] in
theorem degree_rows (x : V) : (G.degree x : ℝ) = ∑ y, G.adjMatrix ℝ x y := by
  simp only [SimpleGraph.adjMatrix_apply]
  exact G.degree_eq_sum_if_adj x

omit [DecidableEq V] in
theorem lift_degree (x : V ⊕ V) :
    (twoLift G s).degree x = G.degree (Sum.elim id id x) := by
  apply Nat.cast_injective (R := ℝ)
  rw [degree_rows, degree_rows, IsAdjMatrix.adjMatrix_toGraph_eq, Fintype.sum_sum_type,
    ← layer_sum G s]
  cases x <;> simp [sum_add_distrib, add_comm]

omit [DecidableEq V] in
theorem lift_regular {d : ℕ} (h : G.IsRegularOfDegree d) : (twoLift G s).IsRegularOfDegree d :=
  fun x => (lift_degree G s x).trans (h.degree_eq _)

theorem signed_cap (b : ℝ) (h : Cap (characteristic G s) b) :
    ∀ x ∈ spectrum ℝ (signed (R := ℝ) G s), x ≤ b := by
  have e : signed (R := ℂ) G s = (signed (R := ℝ) G s).map Complex.ofRealHom := by
    ext i j
    simp only [signed, map_apply, of_apply]
    split <;> [split; skip] <;> simp
  intro x hx
  have hx' := Polynomial.IsRoot.def.mp (mem_spectrum_iff_isRoot_charpoly.mp hx)
  suffices (characteristic G s).IsRoot (Complex.ofRealHom x) from h _ this
  rw [characteristic, e, charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map_apply,
    hx', map_zero]

/-- The optimal one-sided universal-cover bound expressed for the real spectrum. -/
theorem signing_upper {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    ∃ s : G.edgeSet → Bool, ∀ x ∈ spectrum ℝ (signed (R := ℝ) G s), x ≤ radius d := by
  obtain ⟨s, hs⟩ := signing_exists G hd
  exact ⟨s, signed_cap G s _ hs⟩

theorem ramanujan_lift (hg : G.IsBipartite) {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    ∃ s : G.edgeSet → Bool, (twoLift G s).IsBipartite ∧
      ((twoLift G s).adjMatrix ℝ).charpoly =
        (G.adjMatrix ℝ).charpoly * (signed (R := ℝ) G s).charpoly ∧
      ∀ x ∈ spectrum ℝ (signed (R := ℝ) G s), |x| ≤ radius d := by
  obtain ⟨s, hs⟩ := signing_upper G hd
  exact ⟨s, lift_bipartite G s hg, lift_charpoly G s, bipartite_new_abs G s hg _ hs⟩

theorem ramanujan_regular (hg : G.IsBipartite) {d : ℕ} (hr : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) :
    ∃ s : G.edgeSet → Bool, (twoLift G s).IsBipartite ∧ (twoLift G s).IsRegularOfDegree d ∧
      ((twoLift G s).adjMatrix ℝ).charpoly =
        (G.adjMatrix ℝ).charpoly * (signed (R := ℝ) G s).charpoly ∧
      ∀ x ∈ spectrum ℝ (signed (R := ℝ) G s), |x| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  obtain ⟨s, hbi, hc, hb⟩ := ramanujan_lift G hg fun v => (hr.degree_eq v).le
  exact ⟨s, hbi, lift_regular G s hr, hc, by simpa [radius, show ¬d ≤ 1 by omega] using hb⟩

end InterlacingAndEntropy.Spectral
