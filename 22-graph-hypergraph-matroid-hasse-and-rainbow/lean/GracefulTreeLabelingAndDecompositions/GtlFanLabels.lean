import GracefulTreeLabelingAndDecompositions.GtlFanGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

def fanLabel (m n : ℕ) (c : W → Fin 2) (g : W → ℕ) : Option (Fin (m+1) × W) → ℕ
  | none => (m+1)*(n+1)
  | some (i,x) => grid m n c g i x

theorem fan_bound (v : IsGraceful H n g) (x : Option (Fin (m+1) × W)) :
    fanLabel m n c g x ≤ (m+1)*(n+1) := by
  rcases x with _|⟨i,y⟩
  · exact le_rfl
  · exact (grid_bound v (Nat.le_of_lt_succ i.isLt) c y).le

theorem fan_inj (v : IsGraceful H n g) : Function.Injective (fanLabel m n c g) := by
  rintro (_|⟨i,x⟩) (_|⟨j,y⟩) e
  · rfl
  · exact ((grid_bound v (Nat.le_of_lt_succ j.isLt) c y).ne e.symm).elim
  · exact ((grid_bound v (Nat.le_of_lt_succ i.isLt) c x).ne e).elim
  · obtain ⟨p,q⟩ := grid_inj (c := c) v (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (x := x) (y := y) e
    rw [Fin.ext p,q]

theorem realize_row {k : ℕ} (b : Fin 2) (p : k ≤ m) :
    ∃ i : Fin (m+1), row m i b = k := by
  by_cases e : b = 0
  · exact ⟨⟨k,by omega⟩,by simp [row,e]⟩
  · exact ⟨⟨m-k,by omega⟩,by simp [row,e,Nat.sub_sub_self p]⟩

theorem fan_multiple {a : W} (z : g a = 0) {q : ℕ} (p : 1 ≤ q) (b : q ≤ m+1) :
    ∃ i : Fin (m+1), gap ((m+1)*(n+1)) (grid m n c g i a) = q*(n+1) := by
  obtain ⟨i,e⟩ := realize_row (c a) (by omega : m+1-q ≤ m)
  refine ⟨i,?_⟩
  have l := Nat.mul_le_mul_right (n+1) b
  rw [grid,e,z,Nat.add_zero,Nat.sub_mul]
  unfold gap
  omega

end GracefulTreeLabelingAndDecompositions
