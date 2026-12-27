import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Ray

open Finset Matrix

variable {F : Type*} [Field F]

section
variable [Fintype F]

def total (v : F → F) := ∑ i, v i

def centre (v : F → F) := -∑ i, i * v i

def rotate (a : F) (v : F → F) := fun i => v (i+a)

theorem sum_rotate (a : F) (v : F → F) : total (rotate a v) = total v :=
  Equiv.sum_comp (Equiv.addRight a) v

theorem conjugate (a : F) (v : F → F) :
    centre (rotate a v) = centre v + a * total v := by
  have eq : ∑ i, (i+a) * v (i+a) = ∑ i, i * v i :=
    Equiv.sum_comp (Equiv.addRight a) fun i => i * v i
  simp only [add_mul,sum_add_distrib,← mul_sum] at eq
  change (∑ i, i * v (i+a)) + a * total (rotate a v) = _ at eq
  rw [sum_rotate] at eq
  unfold centre rotate
  rw [← eq]
  ring

theorem onto [DecidableEq F] (s z : F) :
    ∃ v : F → F, total v = s ∧ centre v = z := by
  refine ⟨fun i => (if 0 = i then s+z else 0) - (if 1 = i then z else 0),?_,?_⟩
  · simp [total, sum_sub_distrib]
  · simp [centre,mul_sub,sum_sub_distrib]

theorem heisenberg (x a : F) (u v : F → F) :
    let m := fun (b : F) (w : F → F) =>
      !![1,b,centre w; 0,1,total w; 0,0,1]
    m x u * m a v = m (x+a) (u + rotate x v) := by
  have st : total (u + rotate x v) = total u + total v := by
    rw [← sum_rotate x v]
    simp [total, sum_add_distrib]
  have ct : centre (u + rotate x v) = centre u + (centre v + x * total v) := by
    rw [← conjugate]
    simp only [centre, Pi.add_apply,mul_add,sum_add_distrib,neg_add]
  dsimp only
  rw [ct,st]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

end

/-- The conjugates of the middle root subgroup by the two end roots. -/
def flip (i j : F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,0,i,-i*j; 0,1,1,-j; 0,0,1,0; 0,0,0,1]

def ends (a b : F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,a,0,0; 0,1,0,0; 0,0,1,b; 0,0,0,1]

theorem translate (a b i j : F) :
    ends a b * flip i j = flip (a+i) (b+j) * ends a b := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [ends,flip,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem commute (a b i j : F) :
    flip a b * flip i j = flip i j * flip a b := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [flip,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

def rectangle (f : F → F → F) := f 1 1 - f 0 1 - f 1 0 + f 0 0

theorem margins (g h : F → F) :
    rectangle (fun i j => g i + h j) = 0 := by unfold rectangle; ring

theorem mixed (s : F) : rectangle (fun i j => i*j*s) = s := by simp [rectangle]

/-- The four-point difference yields exactly the top corner, in every characteristic. -/
theorem four_flips :
    flip (1:F) 1 * flip 0 0 =
      !![1,0,0,(-1:F); 0,1,0,0; 0,0,1,0; 0,0,0,1] * (flip 0 1 * flip 1 0) := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [flip,Matrix.mul_apply,Fin.sum_univ_succ]

/-- In a common Kummer space the two directions kill every summand
fixed in at least one direction. -/
theorem compatible {V : Type*} [AddCommGroup V] [Module F V]
    (a b : V →ₗ[F] V) (h : a.comp b = b.comp a)
    (x y : V) (hx : a x = x) (hy : b y = y) :
    a (b (x+y)) - a (x+y) - b (x+y) + (x+y) = 0 := by
  have e : a (b x) = b (a x) := LinearMap.congr_fun h x
  simp only [map_add,e,hx,hy]
  abel

end GaloisEmbeddingAndMassey.Ray
