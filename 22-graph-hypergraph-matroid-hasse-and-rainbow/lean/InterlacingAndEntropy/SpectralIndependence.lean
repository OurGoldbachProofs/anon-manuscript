module

public import InterlacingAndEntropy.SpectralRayleigh
public import Mathlib.Combinatorics.SimpleGraph.Clique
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

/-- An independent coordinate subspace forces both nonnegative and nonpositive
inertia to be at least its dimension. -/
theorem inertia (hA : A.IsHermitian) (e : W ↪ V) (hz : A.submatrix e e = 0) :
    Fintype.card W ≤ min #{i | 0 ≤ hA.eigenvalues₀ i} #{i | hA.eigenvalues₀ i ≤ 0} := by
  by_cases h : Fintype.card W = 0
  · simp [h]
  have hn := Fintype.card_le_of_injective e e.injective
  have hzero (i : Fin (Fintype.card W)) : (hA.submatrix e).eigenvalues₀ i = 0 := by
    let u : Fin (Fintype.card W) ≃ W := Fintype.equivOfCardEq (Fintype.card_fin _)
    have h0 := congrFun ((hA.submatrix e).eigenvalues_eq_zero_iff.mpr hz) (u i)
    change (hA.submatrix e).eigenvalues₀ (u.symm (u i)) = 0 at h0
    rwa [u.symm_apply_apply] at h0
  let last : Fin (Fintype.card W) := ⟨Fintype.card W - 1, by omega⟩
  let first : Fin (Fintype.card W) := ⟨0, by omega⟩
  have hu := (interlacing hA e last).2
  have hl := (interlacing hA e first).1
  rw [hzero] at hu hl
  apply le_min
  · let top : Fin (Fintype.card V) := ⟨last.val, by omega⟩
    have hsub : Iic top ⊆ univ.filter (fun i => 0 ≤ hA.eigenvalues₀ i) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, hu.trans
        (hA.eigenvalues₀_antitone (mem_Iic.mp hi))⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [Fin.card_Iic]
    dsimp [top, last]
    omega
  · let bot : Fin (Fintype.card V) := ⟨first.val + (Fintype.card V - Fintype.card W), by
      dsimp [first]; omega⟩
    have hsub : Ici bot ⊆ univ.filter (fun i => hA.eigenvalues₀ i ≤ 0) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,
        (hA.eigenvalues₀_antitone (mem_Ici.mp hi)).trans hl⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [Fin.card_Ici]
    dsimp [bot, first]
    omega

/-- Cvetković's bound for any symmetric real weight matrix supported on edges. -/
theorem cvetkovic (G : SimpleGraph V) (hA : A.IsHermitian)
    (hs : ∀ i j, ¬G.Adj i j → A i j = 0) :
    G.indepNum ≤ min #{i | 0 ≤ hA.eigenvalues₀ i} #{i | hA.eigenvalues₀ i ≤ 0} := by
  obtain ⟨s, hm⟩ := G.maximumIndepSet_exists
  rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum s hm, ← Fintype.card_coe]
  apply inertia hA (Function.Embedding.subtype (· ∈ s))
  ext i j
  apply hs
  intro hij
  exact (G.isIndepSet_iff.mp hm.isIndepSet) i.property j.property hij.ne hij

def bottomIndex (V : Type) [Fintype V] [Nonempty V] : Fin (Fintype.card V) :=
  ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩

theorem min_rayleigh [Nonempty V] (hA : A.IsHermitian) (x : V → ℝ) :
    hA.eigenvalues₀ (bottomIndex V) * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  apply le_rayleigh hA
  intro i _
  apply hA.eigenvalues₀_antitone
  change i.val ≤ Fintype.card V - 1
  omega

theorem bottom_nonpos [Nonempty V] (hA : A.IsHermitian) (hd : ∀ i, A i i = 0) :
    hA.eigenvalues₀ (bottomIndex V) ≤ 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  simpa [hd] using min_rayleigh hA (Pi.single i 1)

/-- Hoffman ratio bound with constant row sum, allowing real edge weights. -/
theorem ratio [Nonempty V] (hA : A.IsHermitian) {d : ℝ} (hd : 0 < d)
    (hrow : A *ᵥ 1 = d • (1 : V → ℝ)) (hdiag : ∀ i, A i i = 0) (s : Finset V)
    (hs : ∀ i ∈ s, ∀ j ∈ s, A i j = 0) :
    (#s : ℝ) ≤ Fintype.card V * (-hA.eigenvalues₀ (bottomIndex V)) /
      (d - hA.eigenvalues₀ (bottomIndex V)) := by
  let n : ℝ := Fintype.card V
  let a : ℝ := #s
  let t := hA.eigenvalues₀ (bottomIndex V)
  have hn : 0 < n := by unfold n; positivity
  have ht : t ≤ 0 := bottom_nonpos hA hdiag
  change a ≤ n * (-t) / (d - t)
  apply (le_div_iff₀ (sub_pos.mpr (ht.trans_lt hd))).mpr
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    exact mul_nonneg hn.le (neg_nonneg.mpr ht)
  have ha' : 0 < a := lt_of_le_of_ne (by unfold a; positivity) (Ne.symm ha)
  let x : V → ℝ := fun i => if i ∈ s then 1 else 0
  have hxA : x ⬝ᵥ A *ᵥ x = 0 := by
    simp only [mulVec, dotProduct, x, mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero,
      Fintype.sum_ite_mem]
    exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => hs i hi j hj
  have hx1 : x ⬝ᵥ 1 = a := by
    simp [x, dotProduct, a]
  have h1x := (dotProduct_comm (1 : V → ℝ) x).trans hx1
  have hxx : x ⬝ᵥ x = a := by
    simp [x, dotProduct, a]
  have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [dotProduct, n]
  have h1A : (1 : V → ℝ) ⬝ᵥ A *ᵥ x = d * a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.isSymm.eq, hrow, smul_dotProduct, h1x]
    rfl
  have h := min_rayleigh hA (n • x - a • (1 : V → ℝ))
  simp only [mulVec_sub, mulVec_smul, hrow, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hxA, hx1, h1x, hxx, h11, h1A, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (mul_pos hn ha')
  unfold t
  linarith only [h]

/-- The independence number of a regular simple graph of positive degree. -/
theorem hoffman [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    let t := (G.isHermitian_adjMatrix ℝ).eigenvalues₀ (bottomIndex V)
    (G.indepNum : ℝ) ≤ Fintype.card V * (-t) / (d - t) := by
  obtain ⟨s, hm⟩ := G.maximumIndepSet_exists
  rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum s hm]
  apply ratio (G.isHermitian_adjMatrix ℝ) (by positivity : 0 < (d : ℝ))
  · ext i
    simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) (v := i) hreg
  · intro i
    simp [SimpleGraph.adjMatrix_apply]
  · intro i hi j hj
    have h : ¬G.Adj i j := fun hij => (G.isIndepSet_iff.mp hm.isIndepSet) hi hj hij.ne hij
    simp [SimpleGraph.adjMatrix_apply, h]

end InterlacingAndEntropy.Spectral
