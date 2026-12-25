import CondensedAnalytic.LiquidTheory.NuclearLaw

/-! Divide a double series by an arbitrary subset of its index grid.
One part is summed by rows, the complement by columns. -/
noncomputable section
open Filter Finset CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.Approx
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.ProductIdeal
variable {p q r a b : ℝ} {u v x y : ℕ → ℝ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}
  {φ : ℕ → E →L[ℝ] ℝ} {s : ℕ → F} {ψ : ℕ → F →L[ℝ] ℝ} {t : ℕ → G}

def cut (f : ℕ → E →L[ℝ] F) (P : Set ℕ) := ∑' i, P.indicator f i

def row (P : Set (ℕ × ℕ)) (i : ℕ) := {j | (i,j) ∈ P}
def column (P : Set (ℕ × ℕ)) (j : ℕ) := {i | (i,j) ∉ P}

def grid (f : ℕ → E →L[ℝ] F) (g : ℕ → F →L[ℝ] G) (z : ℕ × ℕ) :=
  (g z.2).comp (f z.1)

variable [CompleteSpace G]

theorem grid_sum (hf : HasSum (atoms φ s) A) (hg : HasSum (atoms ψ t) D)
    (hφ : Summable (size φ s)) (hψ : Summable (size ψ t)) :
    HasSum (grid (atoms φ s) (atoms ψ t)) (D.comp A) := by
  have hs : Summable (grid (atoms φ s) (atoms ψ t)) := by
    refine (hφ.mul_of_nonneg hψ (size_nn _ _) (size_nn _ _)).of_norm_bounded fun z => ?_
    rw [mul_comm,← atom_norm,← atom_norm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  exact (hf.mapL (D.postcomp E) |>.congr_fun fun i =>
    (hg.mapL ((atoms φ s i).precomp G)).tsum_eq).tsum_eq

variable [CompleteSpace F]

omit [CompleteSpace F] in
lemma sum_rows (P : Set (ℕ × ℕ)) {f : ℕ → E →L[ℝ] F} {g : ℕ → F →L[ℝ] G}
    (hg : Summable g) (h : Summable (grid f g)) :
    HasSum (fun i => (cut g (row P i)).comp (f i)) (∑' z, P.indicator (grid f g) z) := by
  refine (h.indicator P).hasSum.prod_fiberwise fun i => ?_
  refine ((hg.indicator (row P i)).hasSum.mapL ((f i).precomp G)).congr_fun fun j => ?_
  by_cases h : (i,j) ∈ P
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show j ∈ row P i from h)]
    rfl
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show j ∉ row P i from h),map_zero]

omit [CompleteSpace G] in
lemma sum_columns_aux (P : Set (ℕ × ℕ)) {f : ℕ → E →L[ℝ] F} {g : ℕ → F →L[ℝ] G}
    (hf : Summable f) (j : ℕ) :
    HasSum (fun i => Pᶜ.indicator (grid f g) (i,j)) ((g j).comp (cut f (column P j))) := by
  refine ((hf.indicator (column P j)).hasSum.mapL ((g j).postcomp E)).congr_fun fun i => ?_
  by_cases h : (i,j) ∈ Pᶜ
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show i ∈ column P j from h)]
    rfl
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show i ∉ column P j from h),map_zero]

lemma sum_columns (P : Set (ℕ × ℕ)) {f : ℕ → E →L[ℝ] F} {g : ℕ → F →L[ℝ] G}
    (hf : Summable f) (h : Summable (grid f g)) :
    HasSum (fun j => (g j).comp (cut f (column P j))) (∑' z, Pᶜ.indicator (grid f g) z) := by
  have he := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (h.indicator Pᶜ).hasSum
  exact he.prod_fiberwise fun j => sum_columns_aux P hf j

def rowVec (P : Set (ℕ × ℕ)) (s : ℕ → F) (g : ℕ → F →L[ℝ] G) (i : ℕ) : G :=
  cut g (row P i) (s i)

def colFun (P : Set (ℕ × ℕ)) (f : ℕ → E →L[ℝ] F) (ψ : ℕ → F →L[ℝ] ℝ) (j : ℕ) :
    E →L[ℝ] ℝ := (ψ j).comp (cut f (column P j))

theorem partition (P : Set (ℕ × ℕ)) (hf : HasSum (atoms φ s) A) (hg : HasSum (atoms ψ t) D)
    (hφ : Summable (size φ s)) (hψ : Summable (size ψ t)) :
    HasSum (Sum.elim (atoms φ (rowVec P s (atoms ψ t))) (atoms (colFun P (atoms φ s) ψ) t))
      (D.comp A) := by
  have h := grid_sum hf hg hφ hψ
  have he : (∑' z, P.indicator (grid (atoms φ s) (atoms ψ t)) z) +
      (∑' z, Pᶜ.indicator (grid (atoms φ s) (atoms ψ t)) z) = D.comp A := by
    rw [← (h.summable.indicator P).tsum_add (h.summable.indicator Pᶜ)]
    exact (h.congr_fun fun i => by by_cases hi : i ∈ P <;> simp [hi]).tsum_eq
  rw [← he]
  apply HasSum.sum
  · refine (sum_rows P hg.summable h.summable).congr_fun fun i => ?_
    ext v
    exact ((cut (atoms ψ t) (row P i)).map_smul (φ i v) (s i)).symm
  · exact sum_columns P hf.summable h.summable

end CondensedAnalytic.LiquidTheory.ProductIdeal
