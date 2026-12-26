import PoissonMaster.MultiJump.Variable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Mixed

def Segment (w a b : Tape) (n c : ℕ) (x y : ℤ) : Prop :=
  w.length = n ∧ a.length = n ∧ b.length = n ∧ cost w = c ∧ dot w a = x ∧ dot w b = y

theorem Segment.join {w a b v f g : Tape} {n c m d : ℕ} {x y r s : ℤ}
    (h : Segment w a b n c x y) (k : Segment v f g m d r s) :
    Segment (w ++ v) (a ++ f) (b ++ g) (n+m) (c+d) (x+r) (y+s) := by
  obtain ⟨hw,ha,hb,hc,hx,hy⟩ := h
  obtain ⟨hv,hf,hg,hd,hr,hs⟩ := k
  unfold Segment
  unfold cost dot at *
  simp only [List.length_append,hw,ha,hb,hv,hf,hg,List.map_append,
    List.zipWith_append (hw.trans ha.symm),List.zipWith_append (hw.trans hb.symm),
    List.sum_append,hc,hd,hx,hr,hy,hs,and_self]

end PoissonMaster.MultiJump.Mixed
