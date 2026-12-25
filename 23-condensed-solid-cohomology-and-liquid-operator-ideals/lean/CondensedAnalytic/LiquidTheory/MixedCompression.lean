import CondensedAnalytic.LiquidTheory.CoordinateMaps
import CondensedAnalytic.LiquidTheory.MinMax

/-! Compress any norm-summable rank-one representation through Hilbert
spaces. No condition on a preferred coordinate decomposition is used. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum

section
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {T : E →L[ℝ] F} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}

theorem compress_sum (h : HasSum (atoms φ y) T) (B : G →L[ℝ] E) (A : F →L[ℝ] H) :
    HasSum (atoms (fun i => (φ i).comp B) (A ∘ y)) (A.comp (T.comp B)) := by
  let R : (E →L[ℝ] F) →L[ℝ] (G →L[ℝ] F) := B.precomp F
  let L : (G →L[ℝ] F) →L[ℝ] (G →L[ℝ] H) := A.postcomp G
  apply (h.map (L.comp R) (L.comp R).continuous).congr_fun
  intro i
  ext v
  change φ i (B v) • A (y i) = A (φ i (B v) • y i)
  exact (map_smul _ _ _).symm

theorem compress_weight (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F)
    (B : G →L[ℝ] E) (A : F →L[ℝ] H) (i : ℕ) :
    size (fun i => (φ i).comp B) (A ∘ y) i ≤ ‖B‖ * ‖A‖ * size φ y i := by
  unfold size
  apply (mul_le_mul ((φ i).opNorm_comp_le B) (A.le_opNorm (y i))
    (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem compress_moment {r : ℝ} (hr : 0 < r) (h : Moment (size φ y) r)
    (B : G →L[ℝ] E) (A : F →L[ℝ] H) :
    Moment (size (fun i => (φ i).comp B) (A ∘ y)) r ∧
      ∑' i, size (fun i => (φ i).comp B) (A ∘ y) i ^ r ≤
        (‖B‖ * ‖A‖) ^ r * ∑' i, size φ y i ^ r := by
  rw [← tsum_mul_left]
  have hs := (Summable.mul_left ((‖B‖ * ‖A‖) ^ r) h)
  have he (i : ℕ) : size (fun i => (φ i).comp B) (A ∘ y) i ^ r ≤
      (‖B‖ * ‖A‖) ^ r * size φ y i ^ r := by
    rw [← Real.mul_rpow (by positivity) (size_nn _ _ _)]
    exact Real.rpow_le_rpow (size_nn _ _ _) (compress_weight φ y B A i) hr.le
  have ht := Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (size_nn _ _ _) _) he hs
  exact ⟨ht,ht.tsum_le_tsum he hs⟩

end

lemma euclid_lower (T : Euclid n →L[ℝ] Euclid m) {d : ℝ}
    (h : ∀ z, d * ‖z‖ ≤ ‖T z‖) {j : ℕ} (hj : j < n) : d ≤ an T j := by
  cases n with
  | zero => omega
  | succ n =>
    have hh : Lower T (n+1) d :=
      ⟨⊤,inferInstance,by rw [finrank_top,finrank_euclideanSpace,Fintype.card_fin],fun z _ => h z⟩
    exact hh.le.trans (an_anti T (Nat.le_of_lt_succ hj))

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

def block (T : LSeq p →L[ℝ] LSeq q) (hq : 2 ≤ q) (e : Fin n ↪ ℕ) (f : Fin m ↪ ℕ) :=
  (pull hq f).comp (T.comp (push p e))

theorem mixed_lower {T : LSeq p →L[ℝ] LSeq q} {φ : ℕ → LSeq p →L[ℝ] ℝ} {y : ℕ → LSeq q}
    (hs : HasSum (atoms φ y) T) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (h : Moment (size φ y) r)
    (hp : p ≤ 2) (hq : 2 ≤ q) (e f : Fin n ↪ ℕ) {d : ℝ}
    (hd : 0 ≤ d) (hT : ∀ z, d * ‖z‖ ≤ ‖block T hq e f z‖) :
    (n:ℝ) * d ^ r ≤ ((n:ℝ) ^ (rho p - rho q)) ^ r * ∑' i, size φ y i ^ r := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (tsum_nonneg fun i => Real.rpow_nonneg (size_nn _ _ _) _)
  obtain ⟨hh,hb⟩ := compress_moment hr h (push p e) (pull hq f)
  obtain ⟨ha,he⟩ := schatten (compress_sum hs (push p e) (pull hq f)) hr hu hh
  calc
    _ = ∑ _j ∈ range n, d ^ r := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range n, an (block T hq e f) j ^ r := sum_le_sum fun j hj =>
      Real.rpow_le_rpow hd (euclid_lower _ hT (mem_range.mp hj)) hr.le
    _ ≤ ∑' j, an (block T hq e f) j ^ r :=
      Summable.sum_le_tsum _ (fun j _ => Real.rpow_nonneg (an_nonneg _ _) _) ha
    _ ≤ _ := by
      refine (he.trans hb).trans (mul_le_mul_of_nonneg_right ?_
        (tsum_nonneg fun i => Real.rpow_nonneg (size_nn _ _ _) _))
      apply Real.rpow_le_rpow (by positivity) _ hr.le
      refine (mul_le_mul (push_bound hp e) (pull_bound hq f) (norm_nonneg _) (by positivity)).trans ?_
      rw [← Real.rpow_add (by positivity),sub_add_sub_cancel]

end CondensedAnalytic.LiquidTheory.Mixed
