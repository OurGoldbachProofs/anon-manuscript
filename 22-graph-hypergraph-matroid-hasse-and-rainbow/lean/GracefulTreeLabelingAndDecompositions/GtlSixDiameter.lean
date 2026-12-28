import GracefulTreeLabelingAndDecompositions.GtlDepth
import GracefulTreeLabelingAndDecompositions.GtlFanCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

def TwoDeep (H : SimpleGraph W) (a : W) : Prop :=
  (∀ x, H.dist a x ≤ 2) ∧ ∃ y, y ≠ a ∧ ¬H.Adj a y

theorem bouquet_radius (a : W) (t : H.Connected) (d : ℕ)
    (e : ∀ x, H.dist a x ≤ 2) (x : Option (Fin d × W)) :
    (bouquet H a d).dist none x ≤ 3 := by
  rcases x with _|⟨i,y⟩
  · simp
  · let j : H →g bouquet H a d := ⟨fun v => some (i,v),fun {_ _} => bouquet_inner a i⟩
    have r : (bouquet H a d).dist (some (i,a)) (some (i,y)) ≤ H.dist a y :=
      j.dist_le (t a y)
    have p := (bouquet_spoke H a i).reachable.dist_triangle_left (some (i,y))
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (bouquet_spoke H a i)] at p
    have := e y
    omega

theorem bouquet_diameter_six [Finite W] {a : W} (t : H.Connected) (b : TwoDeep H a) (m : ℕ) :
    (bouquet H a (m+2)).diam = 6 := by
  classical
  obtain ⟨p,x,h,r⟩ := b
  have j : (1 : Fin (m+2)) ≠ 0 := by simp
  apply diameter_certificate (bouquet_connected a _ t) (bouquet_step a m)
    none (bouquet_radius a t _ p) (x := some (0,x)) (y := some (1,x))
  simp [potential,depth,h,r,j]

theorem diameter_six_family [Fintype W] {a : W} (t : H.IsTree)
    (v : IsGraceful H n g) (z : g a = 0) (b : TwoDeep H a) (m : ℕ) :
    (bouquet H a (m+2)).IsTree ∧ (bouquet H a (m+2)).diam = 6 ∧
      ∃ u, IsGraceful (bouquet H a (m+2)) ((m+2)*(n+1)) u ∧ u none = 0 := by
  classical
  obtain ⟨c⟩ := delta_color t
  obtain ⟨u,r,s⟩ := bouquet_zero v c z (m+1)
  have l := t.card_edgeFinset
  rw [v.edge_count] at l
  exact ⟨r.tree (by rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,l])
    (bouquet_connected a _ t.connected),bouquet_diameter_six t.connected b m,u,r,s⟩

end GracefulTreeLabelingAndDecompositions
