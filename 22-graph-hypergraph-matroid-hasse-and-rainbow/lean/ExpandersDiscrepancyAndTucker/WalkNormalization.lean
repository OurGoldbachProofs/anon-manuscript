module
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import ExpandersDiscrepancyAndTucker.WalkSpectrum
public import ExpandersDiscrepancyAndTucker.WalkPaths
public import ExpandersDiscrepancyAndTucker.WalkZigzag

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

namespace Chain

def ofWeights (A : V → V → ℝ) {d : ℝ} (hd : 0 < d)
    (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i) (hr : ∀ i, ∑ j, A i j = d) :
    Chain V where
  w i j := A i j / d
  nn i j := div_nonneg (hn i j) hd.le
  sym i j := by rw [hs]
  row i := by rw [← sum_div, hr, div_self hd.ne']

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

def regular (hd : 0 < d) (hr : G.IsRegularOfDegree d) : Chain V :=
  ofWeights (fun i j => if G.Adj i j then 1 else 0) (d := (d:ℝ))
    (by positivity) (by intros; split <;> norm_num)
    (by intro i j; simp only [G.adj_comm (u := i) (v := j)])
    (fun i => by rw [sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, hr i])

def directedEdges (s t : Finset V) : ℕ := ∑ i ∈ s, (t.filter (G.Adj i)).card

variable [DecidableEq V]

theorem normalized_flow (hd : 0 < d) (hr : G.IsRegularOfDegree d) (s t : Finset V) :
    (regular G hd hr).flow s t = (directedEdges G s t : ℝ) / (d:ℝ) := by
  rw [flow_sum,directedEdges,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [regular, ofWeights,← sum_div,sum_boole]

theorem normalized_minimum (P : Chain V) [Nontrivial V] :
    IsLeast {r | ∃ s : Finset V, s.Nonempty ∧ 2*s.card ≤ Fintype.card V ∧
      r = P.flow s sᶜ / (s.card : ℝ)} P.conductance := by
  let S := (univ : Finset (Finset V)).filter (fun s => s.Nonempty ∧ 2*s.card ≤ Fintype.card V)
  let R := fun s : Finset V => P.flow s sᶜ / (s.card : ℝ)
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have sn : S.Nonempty :=
    ⟨{i}, mem_filter.mpr ⟨mem_univ _,singleton_nonempty _,small_one i⟩⟩
  obtain ⟨s,hs,hmin⟩ := S.exists_min_image R sn
  have least (t : Finset V) (ht : t.Nonempty) (h : 2*t.card ≤ Fintype.card V) :
      P.conductance ≤ R t := by
    have := card_pos.mpr ht
    exact (le_div_iff₀ (by positivity)).mpr (P.cut_attained t h)
  obtain ⟨hne,hb⟩ := (mem_filter.mp hs).2
  have c : P.CutBound (R s) := by
    intro t ht
    rcases t.eq_empty_or_nonempty with he|hn
    · subst t; simp [flow_sum]
    have := card_pos.mpr hn
    exact (le_div_iff₀ (by positivity)).mp (hmin t (mem_filter.mpr ⟨mem_univ _,hn,ht⟩))
  refine ⟨⟨s,hne,hb,le_antisymm (least s hne hb) (le_csSup P.cut_bdd c)⟩,?_⟩
  rintro r ⟨t,ht,h,rfl⟩
  exact least t ht h

theorem edge_ratio (hd : 0 < d) (hr : G.IsRegularOfDegree d) [Nontrivial V] :
    IsLeast {r | ∃ s : Finset V, s.Nonempty ∧ 2*s.card ≤ Fintype.card V ∧
      r = (directedEdges G s sᶜ : ℝ) / ((d:ℝ)*s.card)} (regular G hd hr).conductance := by
  simpa only [normalized_flow,div_div] using (regular G hd hr).normalized_minimum

end Chain

namespace Rotation
open Chain
variable {D : Type} [Fintype D] [Nonempty D] [DecidableEq V] (G : Rotation V D)

def transition : Chain V where
  w i j := G.walk (flag {j}) i
  nn i j := div_nonneg (sum_nonneg fun _ _ => by unfold flag; split <;> norm_num) count_pos.le
  sym i j := by
    have b (x : V → ℝ) (v : V) : dot (flag {v}) x = x v := by simp [dot,flag]
    simpa only [b] using G.walk_adj (flag {i}) (flag {j})
  row i := by
    simp only [walk,avg, ← sum_div]
    rw [sum_comm]
    simp [flag,count_pos.ne']

theorem transition_walk : G.transition.step = G.walk := by
  ext x i
  simp only [step,transition,walk,avg,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  simp [flag]

end Rotation
end ExpandersDiscrepancyAndTucker.Walk
