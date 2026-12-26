import TwistCompatibility.Elliptic.Padic.Depth

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

variable {h k x : ℚ_[p]} {a b c : Class}

/-- Torsion representatives in the original root order. -/
def Torsion (h k : ℚ_[p]) (a b : Class) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = cl (-h) + cl (-k) ∧ b = cl (-h)) ∨
  (a = cl h ∧ b = cl h + cl (h-k)) ∨ (a = cl k ∧ b = cl (k-h))

theorem interior (hp : p ≠ 2) (s : Cluster h k) (hk : (cl k).1 = 1)
    (m : At h k x a b c) (hx : ‖x‖ < ‖k‖) : Torsion h k a b := by
  have hc := (m.2.2.2 (ne_norm hx)).trans (small_left hp hx)
  have h1 : c.1 = 1 := by rw [hc,parity_same (norm_neg k),hk]
  have hn : a.1 ≠ b.1 := by
    rw [last_eq m.1,Prod.fst_add] at h1
    intro e
    rw [e,CharTwo.add_self_eq_zero] at h1
    exact zero_ne_one h1
  rcases pair_depth hp s.left m.2.1 m.2.2.1 (fun e => hn (congrArg Prod.fst e)) with u|v|w
  · have hs : ‖h‖ < ‖k‖ := by
      by_contra! he
      have ht := (m.2.2.1 (ne_norm (hx.trans_le he))).trans (small_left hp (hx.trans_le he))
      exact hn (by rw [u,ht,parity_same (norm_neg h)])
    exact Or.inr (Or.inr (Or.inl ⟨u,by rw [second_eq m.1,u,hc,small_left hp hs]⟩))
  · exact Or.inr (Or.inl ⟨by rw [first_eq m.1,v,hc],v⟩)
  exact (hn (w.1.trans w.2.symm)).elim

theorem boundary (hp : p ≠ 2) (s : Cluster h k) (hk : (cl k).1 = 1)
    (m : At h k x a b c) (hx : ‖x‖ = ‖k‖) : Torsion h k a b := by
  by_cases hu : ‖x-k‖ < ‖k‖
  · exact Or.inr (Or.inr (Or.inr (s.near hp m hu)))
  have hz : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact norm_ne_zero_iff.mpr s.right)
  have ht : ‖x-k‖ = ‖k‖ :=
    le_antisymm ((norm_sub_le x k).trans (max_le hx.le le_rfl)) (not_lt.mp hu)
  have hn : x ≠ k := by
    rintro rfl
    exact hz (norm_eq_zero.mp (by rwa [sub_self,norm_zero,eq_comm] at ht))
  have ha := m.2.1 hz
  have hc := m.2.2.2 hn
  have hb : b.1 = 0 := by
    rw [second_eq m.1,ha,hc,Prod.fst_add,parity_same hx,parity_same ht,CharTwo.add_self_eq_zero]
  have hs : ‖x-h‖ < ‖k‖ := by
    by_contra! he
    have hq := le_antisymm ((norm_sub_le x h).trans (max_le hx.le s.size)) he
    have hne : x ≠ h := by
      rintro rfl
      exact s.right (norm_eq_zero.mp (by rwa [sub_self,norm_zero,eq_comm] at hq))
    rw [m.2.2.1 hne,parity_same hq,hk] at hb
    exact one_ne_zero hb
  have u := dominates hp (x := x) (y := x-h) (hs.trans_eq hx.symm)
  have v := dominates hp (x := x-k) (y := x-h) (hs.trans_eq ht.symm)
  rw [sub_sub_cancel] at u
  rw [show x-k-(x-h) = h-k by ring] at v
  exact Or.inr (Or.inr (Or.inl ⟨ha.trans u.symm,by rw [second_eq m.1,ha,hc,u,v]⟩))

theorem torsion_image (hp : p ≠ 2) (s : Cluster h k) (hk : (cl k).1 = 1) :
    Hit h k a b c ↔ a+b+c = 0 ∧ Torsion h k a b := by
  constructor
  · intro t
    refine ⟨trace_zero t,?_⟩
    rcases t with ⟨rfl,rfl,rfl⟩|⟨x,m⟩
    · exact Or.inl ⟨rfl,rfl⟩
    rcases lt_trichotomy ‖x‖ ‖k‖ with hx|hx|hx
    · exact interior hp s hk m hx
    · exact boundary hp s hk m hx
    have he := outside hp (s.size.trans_lt hx) hx m
    exact Or.inl ⟨he.1,he.2.1⟩
  rintro ⟨ht,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [last_eq ht,zero_add]
    exact zero_hit _ _
  · rw [last_eq ht,cancel_pair]
    exact root_zero _ _
  · rw [last_eq ht,← add_assoc,twice,zero_add]
    exact root_left _ _
  · rw [last_eq ht]
    exact root_right _ _

end TwistCompatibility.Elliptic.Odd
