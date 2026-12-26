import CondensedCrown.EndDivisibility
import CondensedCrown.EndSelectors

/-! Compress a nonzero residue to an invertible diagonal modulo the compact ideal. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


theorem thin (hp : 2 ≤ p) (f : matrices p) (h : ¬ vanishesAt f 1) :
    ∃ a b : matrices p, (∀ i, digit p 1 (cell (raw (a*f*b)) i i) ≠ 0) ∧
      ∀ n, ∃ N, ∀ i ≥ N, ∀ j, i ≠ j → digit p n (cell (raw (a*f*b)) i j) = 0 := by
  let R := fun i j => digit p 1 (cell (raw f) i j) ≠ 0
  have hr : ∀ N, ∃ i j, N ≤ i ∧ N ≤ j ∧ R i j := by
    unfold vanishesAt at h
    push Not at h
    intro N
    obtain ⟨M,hM⟩ := column_bound (col_finite hp f) N 1
    obtain ⟨i,hi,j,hij⟩ := h (max M N)
    exact ⟨i,j,by omega,le_of_not_gt (fun hj => hij (hM i (by omega) j hj)),hij⟩
  choose r hrw using row_finite (raw f)
  choose c hcl using col_finite hp f
  let grow (i j : ℕ) := max (r i i) (c j i)
  obtain ⟨u,v,hdiag,hs,hu,hv⟩ := pair_selection R hr grow
  let a := pick u hp hu
  let b := put v hp hv
  have he (i j : ℕ) : cell (raw (a*f*b)) i j = cell (raw f) (u i) (v j) :=
    (put_cell v hp hv (a*f) i j).trans (pick_cell u hp hu f i (v j))
  refine ⟨a,b,fun i => ?_,fun n => ?_⟩
  · rw [he]
    exact hdiag _
  obtain ⟨M,hM⟩ := column_bound (col_finite hp (a*f*b)) n n
  refine ⟨max M n,fun i hi j hij => ?_⟩
  by_cases hj : j < n
  · exact hM i (by omega) j hj
  rw [he]
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · have hsep := hs i j hlt
    unfold grow at hsep
    exact digit_mono (le_trans (le_trans (le_max_right _ _) hi) (hu.id_le i))
      (hrw _ _ _ (by omega))
  have hsep := hs j i hgt
  unfold grow at hsep
  exact digit_mono (le_trans (le_of_not_gt hj) (hu.id_le j)) (hcl _ _ _ (by omega))

lemma normalize_diagonal (hp : 2 ≤ p) (x y : ℕ → Scalar p) (h : ∀ i, y i * x i = 1) :
    diag hp y * diag hp x = 1 := by
  rw [← map_one (constant hp)]
  apply Subtype.ext
  apply End.ext
  apply matrix_ext hp
  intro i j
  change cell (raw (diag hp y * diag hp x)) i j =
    cell (diagonalOp (fun _ => (1 : Scalar p))) i j
  rw [left_diag,diag_cell]
  change y i * cell (diagonalOp x) i j = _
  rw [diag_cell]
  split
  · exact h i
  rw [mul_zero]

theorem reduce_diagonal [Fact p.Prime] (f : matrices p) (h : ¬ vanishesAt f 1) :
    ∃ a b : Algebra p, a * operate p f * b = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨a,b,ha,hb⟩ := thin hp f h
  let x := fun i => cell (raw (a*f*b)) i i
  have hu (i : ℕ) : IsUnit (x i) := digit_unit (ha i)
  let y := fun i => (↑((hu i).unit⁻¹) : Scalar p)
  have hy (i : ℕ) : y i * x i = 1 := (hu i).unit.inv_val
  have hd : operate p (a*f*b) = operate p (diag hp x) := by
    rw [agree hp]
    intro n
    obtain ⟨N,hN⟩ := hb n
    refine ⟨N,fun i hi j => ?_⟩
    change digit p n _ = digit p n (cell (diagonalOp x) i j)
    rw [diag_cell]
    split
    · subst j; rfl
    rw [map_zero]
    exact hN i hi j (by assumption)
  refine ⟨operate p (diag hp y * a),operate p b,?_⟩
  rw [← map_mul,← map_mul,mul_assoc (diag hp y) a,mul_assoc (diag hp y),
    map_mul,hd,← map_mul,normalize_diagonal hp x y hy,map_one]

theorem full [Fact p.Prime] (x : Algebra p) (h : ¬ multipleAt 1 x) :
    ∃ a b : Algebra p, a * x * b = 1 := by
  obtain ⟨f,rfl⟩ := operate_surjective (Fact.out : p.Prime).two_le x
  exact reduce_diagonal f (fun hf => h ((multiple_iff _ _).mpr hf))

end CondensedCrown.Corona
