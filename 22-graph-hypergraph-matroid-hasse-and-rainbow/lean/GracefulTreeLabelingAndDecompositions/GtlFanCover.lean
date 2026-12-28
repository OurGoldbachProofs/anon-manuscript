import GracefulTreeLabelingAndDecompositions.GtlFanLabels
import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

theorem fan_cover (v : IsGraceful H n g) (c : H.Coloring (Fin 2)) {a : W}
    (z : g a = 0) (m : ℕ) :
    Covers (bouquet H a (m+1)) ((m+1)*(n+1)) (fanLabel m n c g) := by
  intro d p t
  by_cases j : d = (m+1)*(n+1)
  · obtain ⟨i,h⟩ := fan_multiple (n := n) (c := c) z (Nat.succ_pos m) le_rfl
    exact ⟨_,_,bouquet_spoke H a i,h.trans j.symm⟩
  obtain ⟨q,r,l,w,e⟩ := radix_split (m := m) (n := n+1) (d := d) (by omega)
  by_cases k : r = 0
  · have h : 1 ≤ q := by
      by_contra! u
      rw [show q = 0 by omega,Nat.zero_mul] at e
      omega
    obtain ⟨i,s⟩ := fan_multiple (n := n) (c := c) z h (by omega : q ≤ m+1)
    exact ⟨_,_,bouquet_spoke H a i,s.trans (by omega)⟩
  · obtain ⟨i,x,y,b,r',u⟩ := grid_internal v c l (by omega : 0 < r) w
    exact ⟨_,_,bouquet_inner a (⟨i,by omega⟩ : Fin (m+1)) r',u.trans e.symm⟩

theorem bouquet_zero [Finite W] (v : IsGraceful H n g) (c : H.Coloring (Fin 2))
    {a : W} (z : g a = 0) (m : ℕ) :
    ∃ u, IsGraceful (bouquet H a (m+1)) ((m+1)*(n+1)) u ∧ u none = 0 := by
  have b := bouquet_count (H := H) a (m+1)
  rw [edge_budget v, Nat.add_comm (m+1) ((m+1)*n),← Nat.mul_succ] at b
  have r := graceful_of_budget b (fan_bound v) (fan_inj v) (fan_cover v c z m)
  exact ⟨_,r.complemented,Nat.sub_self _⟩

end GracefulTreeLabelingAndDecompositions
