import CondensedAnalytic.LiquidTheory.SignScales
import CondensedAnalytic.LiquidTheory.DyadicModel

/-! Entrywise error on finite sections of maps from bounded to
absolutely summable sequences. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Rigidity
variable {n k e L d j : ℕ}
open CondensedAnalytic.LiquidTheory.Mixed CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum
open scoped ENNReal Topology
abbrev Source := LSeq ∞
abbrev Target := LSeq 1
variable {T : Source →L[ℝ] Target} {φ : ℕ → Source →L[ℝ] ℝ} {y : ℕ → Target}
    {r a b : ℝ}

def axis (i : ℕ) : Source := lp.single ∞ i (1 : ℝ)

lemma sign_sum (e : Fin n ↪ ℕ) (ψ : Source →L[ℝ] ℝ) :
    ∑ i, |ψ (axis (e i))| ≤ ‖ψ‖ := by
  let x (i) : ℝ := if 0 ≤ ψ (axis (e i)) then 1 else -1
  have hn : ‖put ∞ e x‖ ≤ 1 := by
    have hp (i) : ‖x i‖ ≤ 1 := by unfold x; split <;> simp
    simpa only [rho,ENNReal.toReal_top,inv_zero,Real.rpow_zero,mul_one] using
      put_sup ∞ e zero_le_one hp
  have he : ψ (put ∞ e x) = ∑ i, |ψ (axis (e i))| := by
    rw [put,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    change x i * ψ (axis (e i)) = _
    unfold x
    split
    · rename_i h; rw [one_mul,abs_of_nonneg h]
    · rename_i h; rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  rw [← he]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((ψ.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)))

lemma out_sum (f : Fin n ↪ ℕ) (v : Target) : ∑ i, |v (f i)| ≤ ‖v‖ := by
  simpa [rho,Real.norm_eq_abs] using sample_one f v

def entry (e f : Fin n ↪ ℕ) (z : Square n) : (Source →L[ℝ] Target) →L[ℝ] ℝ :=
  (coord 1 (f z.2)).comp (ContinuousLinearMap.apply ℝ Target (axis (e z.1)))

lemma rank_entry (e f : Fin n ↪ ℕ) (s : Finset ℕ) :
    RowRank (fun z => entry e f z (CondensedAnalytic.LiquidTheory.Approx.partialSum φ y s)) s.card := by
  let u (i : ℕ) (l) := φ i (axis (e l))
  let v (i : ℕ) (l) := y i (f l)
  have he : (fun z => entry e f z (CondensedAnalytic.LiquidTheory.Approx.partialSum φ y s)) =
      fun z : Square n => ∑ i ∈ s, u i z.1 * v i z.2 := by
    funext z
    rw [CondensedAnalytic.LiquidTheory.Approx.partialSum,map_sum]
    rfl
  rw [he]
  exact rowRank_sum s u v

lemma cost_entry (e f : Fin n ↪ ℕ) (φ : ℕ → Source →L[ℝ] ℝ) (y : ℕ → Target) (i : ℕ) :
    ∑ z, |entry e f z (atoms φ y i)| ≤ size φ y i := by
  have h := mul_le_mul (sign_sum e (φ i)) (out_sum f (y i))
    (sum_nonneg (fun _ _ => abs_nonneg _)) (norm_nonneg _)
  rw [sum_mul] at h
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) h
  rw [mul_sum]
  exact sum_congr rfl fun j _ => abs_mul _ _

theorem error_entry (e f : Fin n ↪ ℕ) (hs : HasSum (atoms φ y) T)
    (ht : Summable (size φ y)) :
    ∑ z, |entry e f z T| ≤ ∑' i, size φ y i := by
  have hh : ∀ z, HasSum (fun i => entry e f z (atoms φ y i)) (entry e f z T) :=
    fun z => hs.mapL (entry e f z)
  have hc : Continuous (fun u : Square n → ℝ => ∑ z, |u z|) :=
    continuous_finsetSum _ fun z _ => (continuous_apply z).abs
  have he : Tendsto (fun s : Finset ℕ => fun z => ∑ i ∈ s, entry e f z (atoms φ y i))
      atTop (𝓝 (fun z => entry e f z T)) := tendsto_pi_nhds.mpr fun z => hh z
  refine le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp he) ht.hasSum
    (Eventually.of_forall fun s => ?_)
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => cost_entry e f φ y i

end CondensedAnalytic.LiquidTheory.Rigidity
