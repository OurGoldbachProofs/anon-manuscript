import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cyclic
open Matrix
abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R
variable {R : Type*} [CommRing R]

def diag (r w : R) : Mat R := !![r,0,0;0,w*r,0;0,0,w^2*r]
def shift (b : R) : Mat R := !![0,1,0;0,0,1;b,0,0]
def coeff (r w u v l : R) : Mat R :=
  u • (1:Mat R)+v • diag r w+l • (diag r w)^2

def norm (a u v l : R) := u^3+a*v^3+a^2*l^3-3*a*u*v*l

theorem unity {w : R} (h : w^2+w+1=0) : w^3=1 := by linear_combination (w-1)*h

theorem normIdentity (r w u v l : R) (h : w^2+w+1=0) :
    (u+v*r+l*r^2)*(u+v*(w*r)+l*(w*r)^2)*(u+v*(w^2*r)+l*(w^2*r)^2)=norm (r^3) u v l := by
  unfold norm
  ring_nf
  grind

theorem cubes (r w b : R) (h : w^2+w+1=0) :
    diag r w ^ 3 = r^3 • (1:Mat R) ∧ shift b ^ 3=b • (1:Mat R) ∧
    shift b * diag r w=w • (diag r w * shift b) := by
  have k := unity h
  have z : w^6=1 := by rw [show 6=3*2 by decide,pow_mul,k,one_pow]
  refine ⟨?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag,shift,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      grind

def loop (a b c : R) : Mat R := !![0,a,0;0,0,b;c,0,0]

theorem loopCube (a b c : R) :
    loop a b c^3=(a*b*c) • (1:Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loop,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem change (r w b u v l : R) (h : w^2+w+1=0) :
    (coeff r w u v l * shift b)^3=(norm (r^3) u v l*b) • (1:Mat R) := by
  have e : coeff r w u v l * shift b =
      loop (u+v*r+l*r^2) (u+v*(w*r)+l*(w*r)^2) ((u+v*(w^2*r)+l*(w^2*r)^2)*b) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [loop,coeff,diag,shift,sq,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  rw [e,loopCube,← mul_assoc,normIdentity _ _ _ _ _ h]

theorem normTwo (a u v : R) : norm a u 0 v=u^3+a^2*v^3 := by simp [norm]

theorem normOne (a u v : R) : norm a u v 0=u^3+a*v^3 := by simp [norm]
end Cyclic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
