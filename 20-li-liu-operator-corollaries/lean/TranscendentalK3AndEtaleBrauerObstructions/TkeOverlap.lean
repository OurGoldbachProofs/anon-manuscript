import TranscendentalK3AndEtaleBrauerObstructions.TkeTransition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic
variable {R : Type*} [CommRing R] {a b c d e f u v l m n t s w : R}

theorem group (h : Slot a b c u v l m t) :
    ((m = a ∨ m = b) ∧ t = u) ∨ ((m = a ∨ m = c) ∧ t = v) ∨
    ((m = b ∨ m = c) ∧ t = l) := by
  unfold Slot at h
  tauto

theorem overlap [IsLocalRing R] (h : IsUnit (24:R)) (hw : w^2 = disc a b c d e f)
    (eu : u = d^2-a*b) (ev : v = e^2-a*c) (el : l = f^2-b*c)
    (p : Slot a b c u v l m t) (q : Slot a b c u v l n s) : Link m t n s := by
  have i : u = d^2-b*a := by rw [eu,mul_comm b]
  have j : v = e^2-c*a := by rw [ev,mul_comm c]
  have k : l = f^2-c*b := by rw [el,mul_comm c]
  have B : w^2 = disc b a c d f e := by rw [hw]; unfold disc; ring
  have C : w^2 = disc c a b e f d := by rw [hw]; unfold disc; ring
  rcases group p with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases group q with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
  · exact same p.1 q.1 eu x y
  · exact bridge h p.1 q.1 p.2.1 q.2.1 eu ev hw x y
  · exact bridge h p.1 q.1 p.2.1 q.2.1 i el B x.symm y
  · exact (bridge h q.1 p.1 q.2.1 p.2.1 eu ev hw y x).rev
  · exact same p.1 q.1 ev x y
  · exact bridge h p.1 q.1 p.2.1 q.2.1 j k C x.symm y.symm
  · exact (bridge h q.1 p.1 q.2.1 p.2.1 i el B y.symm x).rev
  · exact (bridge h q.1 p.1 q.2.1 p.2.1 j k C y.symm x.symm).rev
  · exact same p.1 q.1 el x y

theorem atlas [IsLocalRing R] (h : IsUnit (24:R)) {x y z : R} (hw : w^2 = form x y z)
    (p : Slot (qa x y z) (qb x y z) (qc x y z) (ab x y z) (ac x y z) (bc x y z) m t)
    (q : Slot (qa x y z) (qb x y z) (qc x y z) (ab x y z) (ac x y z) (bc x y z) n s) :
    Nonempty (Surface.QAlg m t ≃ₐ[R] Surface.QAlg n s) :=
  overlap h (hw.trans (determinant x y z)) (minor_ab x y z) (minor_ac x y z) (minor_bc x y z) p q

end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
