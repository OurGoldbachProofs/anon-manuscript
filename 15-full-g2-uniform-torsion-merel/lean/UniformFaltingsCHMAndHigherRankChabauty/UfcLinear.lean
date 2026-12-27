import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

variable {K V D : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

theorem fullLog (L : V →ₗ[K] Module.Dual K D)
    (h : Submodule.span K (Set.range L) = ⊤) :
    L.range.dualCoannihilator = ⊥ := by
  have hr : L.range = ⊤ := by
    rw [← Submodule.span_eq L.range]
    exact h
  rw [hr,Submodule.dualCoannihilator_top]

theorem annihilates (L : V →ₗ[K] Module.Dual K D) (w : D) :
    w ∈ L.range.dualCoannihilator ↔ ∀ v, L v w = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  exact ⟨fun h v => h _ ⟨v,rfl⟩, fun h _ ⟨v,hv⟩ => hv ▸ h v⟩

theorem rankBudget [FiniteDimensional K V] [FiniteDimensional K D]
    (L : V →ₗ[K] Module.Dual K D) :
    Module.finrank K D ≤ Module.finrank K V + Module.finrank K L.range.dualCoannihilator := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L.range
  exact h.symm.le.trans (Nat.add_le_add_right L.finrank_range_le _)

theorem lowRank [FiniteDimensional K V] [FiniteDimensional K D]
    (L : V →ₗ[K] Module.Dual K D) (hr : Module.finrank K V < Module.finrank K D) :
    ∃ w : D, w ≠ 0 ∧ ∀ v, L v w = 0 := by
  have hn : L.range.dualCoannihilator ≠ ⊥ := by
    intro h
    have hb := rankBudget L
    rw [h] at hb
    simp at hb
    exact hr.not_ge hb
  obtain ⟨w,hw,hnw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨w,hnw,(annihilates L w).mp hw⟩

theorem padicWall {p : ℕ} [Fact p.Prime] {g : ℕ}
    (w : Fin g → ℚ_[p]) (h : (1 : Matrix (Fin g) (Fin g) ℚ_[p]).mulVec w = 0) :
    w = 0 := by simpa using h

theorem concreteWall (w : Fin 2 → K)
    (h : (!![1,2;3,5] : Matrix (Fin 2) (Fin 2) K).mulVec w = 0) : w = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i
  · change w 0 = 0
    linear_combination -5 * h0 + 2 * h1
  · change w 1 = 0
    linear_combination 3 * h0 - h1

def fullBlock (K : Type*) [Field K] {g r : ℕ} (h : g ≤ r) : Matrix (Fin r) (Fin g) K :=
  Matrix.of (fun i j => if i = Fin.castLE h j then 1 else 0)

theorem rectangularWall {g r : ℕ} (h : g ≤ r) (w : Fin g → K)
    (ha : (fullBlock K h).mulVec w = 0) : w = 0 := by
  funext i
  have he := congrFun ha (Fin.castLE h i)
  simpa [fullBlock, Matrix.mulVec, dotProduct] using he

end Ufc
