import Char2Symplectic.HermExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Hermitian
open Matrix
open scoped Classical symmDiff

variable {ι K : Type*}

/-- Reachability from the empty set by even neighbors. -/
inductive Reach (P : Set ι → Prop) : Set ι → Prop
  | start (h : P ∅) : Reach P ∅
  | step {X : Set ι} (hx : Reach P X) (i j : ι) (hne : i ≠ j)
      (miss : ¬P (X ∆ {i})) (hit : P (X ∆ {i,j})) : Reach P (X ∆ {i,j})

/-- A necessary part of the even cover conditions, just at the empty reference. -/
def CoverAtEmpty (P : Set ι → Prop) : Prop :=
  ∃ C : Set ι → Prop,
    (∀ X, Reach P X → C X) ∧
    (∀ X, C X → ∀ i ∈ X, ∃ j ∈ X, i ≠ j ∧ C {i,j}) ∧
    (∀ i j : ι, i ≠ j → C {i,j} → ¬P {i,j} → P {j})

variable [Field K]

theorem isolated {H : Matrix ι ι K} [Fintype ι] [DecidableEq ι]
    {X : Set ι} (i : X) (h : ∀ j : X, H i.val j.val = 0) : ¬ Feasible H X :=
  fun hx => hx (det_eq_zero_of_row_eq_zero i h)

variable [StarRing K]

/-- The order is i,k,a,b,c. -/
def bridge (w : K) : Matrix (Fin 5) (Fin 5) K :=
  !![1, 1,      0, 0, 0;
     1, 0,      0, 0, 1;
     0, 0,      0, 1, w;
     0, 0,      1, 0, 1;
     0, 1, star w, 1, 0]

theorem bridge_hermitian (w : K) : (bridge w).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bridge]

def root : Set (Fin 5) := {0,1}
def middle : Set (Fin 5) := {0,1,2,3}
def last : Set (Fin 5) := {0,2,3,4}

theorem bridge_hits {w : K} (hw : star w + w = 1) :
    Feasible (bridge w) ∅ ∧ Feasible (bridge w) root ∧
      Feasible (bridge w) middle ∧ Feasible (bridge w) last := by
  simp only [feasible_iff, Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨v, hv, h⟩
    apply hv
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    have h₃ := congrFun h 3
    have h₄ := congrFun h 4
    norm_num [mulVec, dotProduct, Fin.sum_univ_five, rows, root, middle, last, bridge,
      Matrix.one_apply] at h₀ h₁ h₂ h₃ h₄
  · ext i
    fin_cases i <;> assumption
  · ext i
    fin_cases i <;> simp_all
  · ext i
    fin_cases i <;> simp_all
  · have hc : v 4 = 0 := by
      linear_combination star w * h₃ + h₂ - h₄ + h₁ - v 4 * hw
    ext i
    fin_cases i <;> simp_all

theorem bridge_misses {w : K} (hw : star w + w = 1) :
    ¬ Feasible (bridge w) {1} ∧ ¬ Feasible (bridge w) {0,1,2} ∧
      ¬ Feasible (bridge w) Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isolated ⟨1, by simp⟩ (by
      rintro ⟨i,hi⟩
      simp only [Set.mem_singleton_iff] at hi
      subst i
      rfl))
  · exact (isolated ⟨2, by simp⟩ (by
      rintro ⟨i,hi⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl <;> rfl))
  · rw [feasible_iff, not_ne_iff, ← exists_mulVec_eq_zero_iff]
    refine ⟨![-1, 1, -1, -w, 1], ?_, ?_⟩
    · exact fun he => one_ne_zero (α := K) (congrFun he 1)
    · ext i
      fin_cases i <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_five, rows, bridge]
      linear_combination -hw

theorem bridge_reach {w : K} (hw : star w + w = 1) :
    Reach (Feasible (bridge w)) last := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := bridge_hits hw
  obtain ⟨m₁,m₂,m₃⟩ := bridge_misses hw
  have h₄ : Reach (Feasible (bridge w)) root := by
    have hr := Reach.start h₀
    rw [show root = ∅ ∆ ({1,0} : Set (Fin 5)) by ext i; simp [Set.mem_symmDiff, root, or_comm]]
      at h₁ ⊢
    exact hr.step 1 0 (by decide) (by rw [show (∅ : Set (Fin 5)) ∆ {1} = {1} by exact bot_symmDiff _]; exact m₁) h₁
  have h₅ : Reach (Feasible (bridge w)) middle := by
    have hma : root ∆ {2} = {0,1,2} := by
      ext i
      fin_cases i <;> norm_num [root, Set.mem_symmDiff]
    have hmb : root ∆ {2,3} = middle := by
      ext i
      fin_cases i <;> norm_num [root, middle, Set.mem_symmDiff]
    rw [← hmb] at h₂ ⊢
    exact h₄.step 2 3 (by decide) (hma.symm ▸ m₂) h₂
  have hmc : middle ∆ {4} = Set.univ := by
    ext i
    fin_cases i <;> norm_num [middle, Set.mem_symmDiff]
  have hmd : middle ∆ {4,1} = last := by
    ext i
    fin_cases i <;> norm_num [middle, last, Set.mem_symmDiff]
  rw [← hmd] at h₃ ⊢
  exact h₅.step 4 1 (by decide) (hmc.symm ▸ m₃) h₃

theorem bridge_obstruction {w : K} (hw : star w + w = 1) :
    ¬ CoverAtEmpty (Feasible (bridge w)) := by
  rintro ⟨C, hreach, hex, hor⟩
  obtain ⟨j, hj, hne, hc⟩ := hex last (hreach _ (bridge_reach hw)) 0 (by simp [last])
  have hj0 : (bridge w) j 0 = 0 ∧ (bridge w) j j = 0 := by
    simp only [last, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · contradiction
    all_goals exact ⟨rfl, rfl⟩
  have hn : ¬ Feasible (bridge w) {0,j} := by
    exact (isolated ⟨j, by simp⟩ (by
      rintro ⟨i, hi⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · exact hj0.1
      · exact hj0.2))
  exact (isolated (H := bridge w) (X := {j}) ⟨j, by simp⟩ (by
    rintro ⟨i, hi⟩
    simp only [Set.mem_singleton_iff] at hi
    subst i
    exact hj0.2)) (hor 0 j hne hc hn)

end Char2Symplectic.Hermitian
