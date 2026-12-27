module

public import StructuralGraphsAndMatroidFlow.SpecProjector

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

open Polynomial Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- Simultaneously diagonalize the adjacency matrix and the all-ones matrix. -/
lemma jointEigenvalues {G : SimpleGraph V} [DecidableRel G.Adj]
    {d l : ℕ} (h : G.IsSRGWith (Fintype.card V) d l 1) {t : ℝ}
    (ht : t = 1 - (l : ℝ)) :
    ∃ a b : V → ℝ,
      (G.adjMatrix ℝ).charpoly = ∏ i, (X - C (a i)) ∧
      (∑ i, a i) = 0 ∧
      (∑ i, b i) = (Fintype.card V : ℝ) ∧
      ∀ i, (b i = 0 ∧ (a i)^2 + t * a i = (d : ℝ) - 1) ∨
        (b i = (Fintype.card V : ℝ) ∧ a i = d) := by
  let A := G.adjMatrix ℝ
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let a := hA.eigenvalues
  let b i := (a i)^2 + t * a i - ((d : ℝ) - 1)
  let F := Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have ha : F (diagonal a) = A := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem.symm
  have hb : F (diagonal b) = J := by
    have eq : diagonal b = diagonal a * diagonal a + t • diagonal a -
        ((d : ℝ) - 1) • (1 : Matrix V V ℝ) := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases he : i = j
      · subst j
        simp [b, sq]
      · simp [he]
    rw [eq, map_sub, map_add, map_mul, map_smul, map_smul, map_one, ha]
    have he : A * A = ((d : ℝ) - 1) • (1 : Matrix V V ℝ) - t • A + J :=
      quadraticAdjacency h ht
    rw [he]
    abel
  have hjj : diagonal b * diagonal b = (Fintype.card V : ℝ) • diagonal b := by
    apply (show Function.Injective F from F.injective)
    rw [map_mul, map_smul, hb]
    exact allOnes_mul J (fun _ _ => rfl)
  have haj : diagonal a * diagonal b = (d : ℝ) • diagonal b := by
    apply (show Function.Injective F from F.injective)
    rw [map_mul, map_smul, ha, hb]
    ext i j
    simp [A, J, G.adjMatrix_mul_apply, h.regular i]
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · exact hA.charpoly_eq
  · rw [← Matrix.trace_diagonal, ← Matrix.trace_map F, ha]
    exact G.trace_adjMatrix ℝ
  · rw [← Matrix.trace_diagonal, ← Matrix.trace_map F, hb]
    simp [J, trace]
  intro i
  by_cases he : b i = 0
  · exact .inl ⟨he, sub_eq_zero.mp he⟩
  have hi := congrArg (fun M : Matrix V V ℝ => M i i) hjj
  have hi' := congrArg (fun M : Matrix V V ℝ => M i i) haj
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    smul_eq_mul] at hi hi'
  exact .inr ⟨mul_right_cancel₀ he hi, mul_right_cancel₀ he hi'⟩

set_option maxHeartbeats 1200000 in
/-- Full characteristic polynomial and the exact multiplicity equation.
For Moore parameters take t = 1. For friendship parameters take t = 0. -/
theorem adjacencyCharpoly [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d l : ℕ} (h : G.IsSRGWith (Fintype.card V) d l 1) {s t : ℝ}
    (ht : t = 1 - (l : ℝ)) (hs : s ^ 2 = 4 * ((d : ℝ) - 1) + t^2) :
    ∃ m k : ℕ, m + k + 1 = Fintype.card V ∧
      (G.adjMatrix ℝ).charpoly = (X - C (d : ℝ)) *
        (X - C ((s - t) / 2)) ^ m * (X - C ((-s - t) / 2)) ^ k ∧
      ((m : ℝ) - k) * s = t * ((Fintype.card V : ℝ) - 1) - 2 * d := by
  classical
  obtain ⟨a,b,hp,ha,hb,he⟩ := jointEigenvalues h ht
  let D := univ.filter fun i => b i ≠ 0
  let N := univ.filter fun i => ¬ b i ≠ 0
  let P := N.filter fun i => a i = (s - t) / 2
  let M := N.filter fun i => ¬ a i = (s - t) / 2
  have h0 (i) (hi : i ∈ N) : b i = 0 := not_not.mp (mem_filter.mp hi).2
  have h1 (i) (hi : i ∈ D) : b i = (Fintype.card V : ℝ) ∧ a i = d :=
    (he i).resolve_left fun hz => (mem_filter.mp hi).2 hz.1
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hd : D.card = 1 := by
    have hb' : (∑ i ∈ D, b i) + (∑ i ∈ N, b i) = (Fintype.card V : ℝ) :=
      (sum_filter_add_sum_filter_not univ (fun i => b i ≠ 0) b).trans hb
    rw [Finset.sum_eq_zero h0, add_zero,
      Finset.sum_congr rfl (fun i hi => (h1 i hi).1), Finset.sum_const, nsmul_eq_mul] at hb'
    have : (D.card : ℝ) = 1 := mul_right_cancel₀ hn (hb'.trans (one_mul _).symm)
    exact_mod_cast this
  have hm (i) (hi : i ∈ M) : a i = (-s - t) / 2 := by
    obtain ⟨hiN, hiP⟩ := mem_filter.mp hi
    have hh := ((he i).resolve_right fun h' => hn (h'.1.symm.trans (h0 i hiN))).2
    have hz : (a i - (s - t) / 2) * (a i - (-s - t) / 2) = 0 := by
      linear_combination hh - hs / 4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hiP))
  have hv : P.card + M.card + 1 = Fintype.card V := by
    have hDN : D.card + N.card = Fintype.card V :=
      (card_filter_add_card_filter_not (s := univ) (fun i => b i ≠ 0)).trans card_univ
    have hPM : P.card + M.card = N.card := card_filter_add_card_filter_not _
    omega
  have hf (i) (hi : i ∈ P) : a i = (s - t) / 2 := (mem_filter.mp hi).2
  refine ⟨P.card, M.card, hv, ?_, ?_⟩
  · rw [hp, ← prod_filter_mul_prod_filter_not univ (fun i => b i ≠ 0),
      ← prod_filter_mul_prod_filter_not N (fun i => a i = (s - t) / 2),
      Finset.prod_congr (s₁ := D) rfl (fun i hi => congrArg (fun v => X - C v) (h1 i hi).2),
      Finset.prod_congr (s₁ := P) rfl (fun i hi => congrArg (fun v => X - C v) (hf i hi)),
      Finset.prod_congr (s₁ := M) rfl (fun i hi => congrArg (fun v => X - C v) (hm i hi)),
      Finset.prod_const, Finset.prod_const, Finset.prod_const, hd, pow_one, mul_assoc]
  · rw [← sum_filter_add_sum_filter_not univ (fun i => b i ≠ 0),
      ← sum_filter_add_sum_filter_not N (fun i => a i = (s - t) / 2),
      Finset.sum_congr (s₁ := D) rfl (fun i hi => (h1 i hi).2),
      Finset.sum_congr (s₁ := P) rfl hf, Finset.sum_congr (s₁ := M) rfl hm,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, hd] at ha
    simp only [nsmul_eq_mul, Nat.cast_one] at ha
    rw [← hv]
    push_cast
    linear_combination 2 * ha

end Spectral
end StructuralGraphsAndMatroidFlow
