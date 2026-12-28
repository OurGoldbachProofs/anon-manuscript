import GracefulTreeLabelingAndDecompositions.GtlLabels
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def zig (m i : ℕ) := if i%2 = 0 then i/2 else m-i/2

theorem zig_bound {i m : ℕ} (p : i ≤ m) : zig m i ≤ m := by
  unfold zig
  split <;> omega

theorem zig_inj {i j m : ℕ} (p : i ≤ m) (q : j ≤ m) (e : zig m i = zig m j) : i = j := by
  unfold zig at e
  split_ifs at e <;> omega

theorem zig_gap {i m : ℕ} (p : i < m) : gap (zig m i) (zig m (i+1)) = m-i := by
  unfold gap zig
  split_ifs <;> omega

theorem path_gap {m : ℕ} {x y : Fin (m+1)} (a : (SimpleGraph.pathGraph (m+1)).Adj x y) :
    gap (zig m x) (zig m y) = m - min x.val y.val := by
  rcases SimpleGraph.pathGraph_adj.mp a with t | t
  · rw [← t,zig_gap (by omega),min_eq_left (by omega)]
  · rw [gap_comm,← t,zig_gap (by omega),min_eq_right (by omega)]

theorem path_alpha (m : ℕ) :
    IsAlpha (SimpleGraph.pathGraph (m+1)) m (m/2) (fun x => zig m x) where
  bound x := zig_bound (by omega)
  inj := by
    intro x y e
    exact Fin.ext (zig_inj (m := m) (by omega) (by omega) e)
  covers := by
    intro d a b
    let x : Fin (m+1) := ⟨m-d,by omega⟩
    let y : Fin (m+1) := ⟨m-d+1,by omega⟩
    have e : (SimpleGraph.pathGraph (m+1)).Adj x y := SimpleGraph.pathGraph_adj.mpr (.inl rfl)
    exact ⟨x,y,e,(path_gap e).trans (by dsimp [x,y]; omega)⟩
  unique := by
    intro x y u v a b e
    rw [path_gap a,path_gap b] at e
    rw [SimpleGraph.pathGraph_adj] at a b
    simp only [Same,Fin.ext_iff]
    omega
  cut := by omega
  cross := by
    intro x y a
    rw [SimpleGraph.pathGraph_adj] at a
    dsimp only [zig]
    split_ifs <;> omega

end GracefulTreeLabelingAndDecompositions
