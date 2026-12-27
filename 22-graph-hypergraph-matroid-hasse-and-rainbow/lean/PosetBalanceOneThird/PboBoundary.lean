import PosetBalanceOneThird.PboInduction
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
variable [Fintype α] (z : α) (s : Finset α) (u : Bool → ℝ) (f : Finset α → ℝ)

theorem chart_pair (v : Bool → ℝ) :
    form (chart z s 1 f) (fun i => u i.1) (fun i => v i.1) =
    step z u (step z v f) s := by
  simp only [form,chart_row,Pi.one_apply,one_mul,step]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ready z s i
  · simp only [hi, ↓reduceIte]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split
    next hk =>
      have e : (proj z s i k).1 = k.1 := by
        unfold proj
        split
        · rfl
        next h => exact same_side hi hk h
      rw [e,mul_comm]
    rfl
  simp [hi]

def point (b c : Bool) : ℝ := if b = c then 1 else 0

def tilt (t : ℝ) (b c : Bool) : ℝ := if b = c then 1 else t

def countPath (dirs : List Bool) : ℝ := paths z (dirs.map point) s

def smooth (dirs : List Bool) (t : ℝ) : ℝ := paths z (dirs.map (tilt t)) s

theorem smooth_zero (dirs : List Bool) : smooth z s dirs 0 = countPath z s dirs := rfl

theorem smooth_cont (dirs : List Bool) : Continuous (smooth z s dirs) := by
  induction dirs generalizing s with
  | nil => exact continuous_const
  | cons b l ih =>
    unfold smooth
    simp only [List.map_cons,paths,step]
    apply continuous_finsetSum
    intro i _
    by_cases h : ready z s i
    · simp only [h,↓reduceIte]
      apply Continuous.mul _ (ih (cut s i))
      unfold tilt
      by_cases e : b = i.1
      · simp only [e, ↓reduceIte]; exact continuous_const
      simp only [e, ↓reduceIte]
      exact continuous_id
    simp only [h,↓reduceIte]
    exact continuous_const

theorem positive_pair (dirs : List Bool) (hl : dirs.length + 2 = s.card) {t : ℝ} (ht : 0 < t) :
    smooth z s (false::false::dirs) t * smooth z s (true::true::dirs) t ≤
      smooth z s (false::true::dirs) t ^ 2 := by
  let us := dirs.map (tilt t)
  have hu : ∀ v ∈ us, ∀ b, 0 < v b := by
    intro v hv b
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    unfold tilt
    split
    · exact zero_lt_one
    exact ht
  have hc := positive_chart z s us hu (by simpa only [us,List.length_map] using hl) 1
  have hp : 0 < smooth z s (false::false::dirs) t := by
    apply paths_pos
    · intro v hv b
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      unfold tilt
      split
      · exact zero_lt_one
      exact ht
    simp only [List.length_map,List.length_cons]; omega
  unfold smooth at hp ⊢
  simp only [List.map_cons,paths,← chart_pair] at hp ⊢
  exact hc _ _ hp

/-- Rank log-concavity in the word model, with all zero cases included by continuity. -/
theorem path_log_concave (dirs : List Bool) (hl : dirs.length + 2 = s.card) :
    countPath z s (false::false::dirs) * countPath z s (true::true::dirs) ≤
      countPath z s (false::true::dirs) ^ 2 := by
  have hlhs := ((smooth_cont z s (false::false::dirs)).mul
    (smooth_cont z s (true::true::dirs))).tendsto 0
  have hrhs := ((smooth_cont z s (false::true::dirs)).pow 2).tendsto 0
  let b := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hb : b ≤ nhds 0 := nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (hlhs.mono_left hb) (hrhs.mono_left hb)
    (Filter.mem_of_superset self_mem_nhdsWithin fun _ ht => positive_pair z s dirs hl ht)

end
end PosetBalanceOneThird
