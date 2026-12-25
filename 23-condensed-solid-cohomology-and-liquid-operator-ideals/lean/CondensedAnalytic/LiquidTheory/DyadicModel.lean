import CondensedAnalytic.LiquidTheory.NullEndpoint
import Mathlib.Data.Nat.Log

/-! An explicit family with the exact liquid threshold, including
maps to c₀. Coordinates 0,... are partitioned by n+1 in [2^j,2^(j+1)). -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx Spectrum
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] {T : LSeq p →L[ℝ] LSeq q}
  {a r σ K : ℝ}

def addresses (j : ℕ) : Fin (2^j) ↪ ℕ :=
  ⟨fun i => 2^j-1+i.val,fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩

lemma addresses_cover (i : ℕ) : ∃ j k, addresses j k = i := by
  let j := Nat.log 2 (i+1)
  have h₁ : 2^j ≤ i+1 := Nat.pow_log_le_self _ (by omega)
  have h₂ : i+1 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have hp : 0 < (2:ℕ)^j := by positivity
  refine ⟨j,⟨i+1-2^j,by omega⟩,?_⟩
  change 2^j-1+(i+1-2^j) = i
  omega

lemma addresses_before {j k : ℕ} (h : j < k) (i : Fin (2^j)) (l : Fin (2^k)) :
    addresses j i < addresses k l := by
  have he : 2^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at he
  have hp : 0 < (2:ℕ)^j := by positivity
  change 2^j-1+i.val < 2^k-1+l.val
  omega

def diagonal (σ : ℝ) : Rows 0 where
  input j := addresses j
  output := addresses
  matrix j := ((2:ℝ)^j)^(-σ) • (1 : Signs (2^j))
  covers := addresses_cover
  unique j j' i i' h := by
    rcases lt_trichotomy j j' with hj|rfl|hj
    · exact ((addresses_before hj i i').ne h).elim
    · rfl
    exact ((addresses_before hj i' i).ne h.symm).elim

lemma diagonal_bound (σ : ℝ) : (diagonal σ).Bound σ 1 := by
  intro j i
  have hn : 0 < ((2:ℝ)^j)^(-σ) := by positivity
  simp [diagonal,Matrix.one_apply,apply_ite abs,abs_of_pos hn]

lemma diagonal_apply (h : (diagonal σ).Realizes T) (x : LSeq p) (j : ℕ) (i : Fin (2^j)) :
    T x (addresses j i) = ((2:ℝ)^j)^(-σ) * x (addresses j i) := by
  simpa [diagonal,Matrix.one_apply] using h x j i

lemma diagonal_corners (hq : 2 ≤ q) (h : (diagonal σ).Realizes T) : Corners T hq σ 1 := by
  intro N
  refine ⟨2^N,Nat.lt_two_pow_self.le,addresses N,addresses N,fun z => ?_⟩
  have he : block T hq (addresses N) (addresses N) z = ((2:ℝ)^N)^(-σ) • z := by
    ext i
    change T (push p (addresses N) z) (addresses N i) = ((2:ℝ)^N)^(-σ) * z i
    rw [diagonal_apply h]
    exact congrArg (((2:ℝ)^N)^(-σ) * ·) (put_in (p := p) _ _ _)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),one_mul,Nat.cast_pow]
  norm_num

theorem diagonal_iff (hp : p ≤ 2) (hq : 2 ≤ q) (ha : 0 < a) (hu : a ≤ 1) :
    (∃ T : LSeq p →L[ℝ] LSeq q, (diagonal σ).Realizes T ∧ LiquidExpansion T a) ↔
      a⁻¹ - rho p + rho q < σ := by
  refine ⟨?_,(diagonal σ).liquid p q zero_le_one (diagonal_bound σ) ha hu⟩
  rintro ⟨T,hT,h⟩
  exact strict_lower hp hq zero_lt_one (diagonal_corners hq hT) hu h

theorem diagonal_c₀ (hp : p ≤ 2) (ha : 0 < a) (hu : a ≤ 1) :
    (∃ T : LSeq p →L[ℝ] nullSpace,
      (diagonal σ).Realizes (toBounded.comp T) ∧ LiquidExpansion T a) ↔ a⁻¹ - rho p < σ := by
  have he : gap p ∞ a = a⁻¹ - rho p := by simp [gap,rho]
  rw [← he]
  refine ⟨?_,(diagonal σ).null_liquid p zero_le_one (diagonal_bound σ) ha hu⟩
  rintro ⟨T,hT,h⟩
  exact strict_lower hp le_top zero_lt_one (diagonal_corners le_top hT) hu (include_liquid h)

end CondensedAnalytic.LiquidTheory.Mixed
