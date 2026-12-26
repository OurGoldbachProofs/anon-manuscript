import TwistCompatibility.Elliptic.SharpCounts.EqParams

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable {m g l d : ℕ}
structure Form (K : Type) [Field K] (n m g l : ℕ) where
  A : System K n m g l
  r : Col K m
  s : Col K m
  affine : ∀ u v, A.X (u+v) = A.X u + A.X v - A.X 0
  lower : ∀ x y j, A.H x j + A.J y j =
    (r j * ((A.B *ᵥ x) j + A.bx j) + s j * ((A.B *ᵥ y) j + A.by' j))^2

namespace Form
variable (D : Form K n m g l) (t : Col K m)

def h (x y : Col K n) : Col K m := fun j =>
  D.r j * (D.A.B *ᵥ x) j + D.s j * (D.A.B *ᵥ y) j

def ell (x y : Col K n) : Col K m := fun j =>
  D.r j * ((D.A.B *ᵥ x) j + D.A.bx j) + D.s j * ((D.A.B *ᵥ y) j + D.A.by' j)

def u (x y : Col K n) : Col K m := fun j =>
  t j * ((D.A.B *ᵥ x) j + D.A.bx j) + D.s j * D.ell x y j

def v (x y : Col K n) : Col K m := fun j =>
  t j * ((D.A.B *ᵥ y) j + D.A.by' j) + D.r j * D.ell x y j

def du (x y : Col K n) : Col K m := fun j =>
  t j * (D.A.B *ᵥ x) j + D.s j * D.h x y j

def dv (x y : Col K n) : Col K m := fun j =>
  t j * (D.A.B *ᵥ y) j + D.r j * D.h x y j

theorem u_add (x y a b : Col K n) :
    D.u t (x+a) (y+b) = D.u t x y + D.du t a b := by
  ext; simp [u,du,h,ell,mulVec_add]; ring

theorem v_add (x y a b : Col K n) :
    D.v t (x+a) (y+b) = D.v t x y + D.dv t a b := by
  ext; simp [v,dv,h,ell,mulVec_add]; ring

def eqs (x y : Col K n) : Col K n := D.A.top (x,y,D.u t x y,D.v t x y)

def M := D.A.G + D.A.Nᵀ * (diagonal t * D.A.B)

def err (i : Fin n) (a b c e : Col K n) (j : Fin m) :=
  D.A.N j i * ((D.r j * a i + D.s j * b i) * D.h c e j +
    (D.r j * c i + D.s j * e i) * D.h a b j)

def linX (a b : Col K n) := D.A.G *ᵥ a + D.A.Nᵀ *ᵥ D.du t a b

def linY (a b : Col K n) := D.A.G *ᵥ b + D.A.Nᵀ *ᵥ D.dv t a b

theorem group_terms (i : Fin n) (a b c e : Col K n) :
    a i * D.linY t c e i + b i * D.linX t c e i +
    c i * D.linY t a b i + e i * D.linX t a b i =
    a i * (D.M t *ᵥ e) i + b i * (D.M t *ᵥ c) i +
    c i * (D.M t *ᵥ b) i + e i * (D.M t *ᵥ a) i + ∑ j, D.err i a b c e j := by
  have h₁ (x y : Col K n) : D.linX t x y i =
      (D.M t *ᵥ x) i + ∑ j, D.A.N j i * (D.s j * D.h x y j) := by
    simp only [linX,M,add_mulVec,← mulVec_mulVec,Pi.add_apply,add_assoc]
    congr 1
    simp [mulVec,dotProduct,du,diagonal_apply,mul_add,sum_add_distrib]
  have h₂ (x y : Col K n) : D.linY t x y i =
      (D.M t *ᵥ y) i + ∑ j, D.A.N j i * (D.r j * D.h x y j) := by
    simp only [linY,M,add_mulVec,← mulVec_mulVec,Pi.add_apply,add_assoc]
    congr 1
    simp [mulVec,dotProduct,dv,diagonal_apply,mul_add,sum_add_distrib]
  have aux : (∑ j, D.err i a b c e j) =
      ∑ j, (a i * (D.A.N j i * (D.r j * D.h c e j)) +
        b i * (D.A.N j i * (D.s j * D.h c e j)) +
        c i * (D.A.N j i * (D.r j * D.h a b j)) +
        e i * (D.A.N j i * (D.s j * D.h a b j))) := by
    apply sum_congr rfl
    intro j _
    unfold err
    ring
  simp only [h₁,h₂,aux,mul_add,mul_sum,sum_add_distrib]
  abel

variable [CharP K 2]

theorem straight {x y : Col K n} {u' v' : Col K m} (hz : D.A.good (x,y,u',v')) :
    ∃ w, u' = D.u w x y ∧ v' = D.v w x y := by
  have hj (j : Fin m) := hz.1.2.2.1 j
  have ht (j : Fin m) := congrFun hz.2.2.1 j
  simp only [System.bottom,Pi.zero_apply] at ht
  have he (j : Fin m) : ∃ w : K,
      u' j = w * ((D.A.B *ᵥ x) j + D.A.bx j) + D.s j * D.ell x y j ∧
      v' j = w * ((D.A.B *ᵥ y) j + D.A.by' j) + D.r j * D.ell x y j := by
    apply line
    · simpa only [ne_eq,add_eq_zero_iff_eq_neg,CharTwo.neg_eq] using hj j
    rw [← D.lower,← add_assoc]
    exact ht j
  choose w hw using he
  exact ⟨w,funext (fun j => (hw j).1),funext (fun j => (hw j).2)⟩

set_option maxHeartbeats 900000 in
theorem polar (i : Fin n) (x y a b c e : Col K n) :
    D.eqs t (x+a+c) (y+b+e) i =
    D.eqs t (x+a) (y+b) i + (D.eqs t (x+c) (y+e) i - D.eqs t x y i) +
      (a i * e i + b i * c i +
        (a i * D.linY t c e i + b i * D.linX t c e i +
         c i * D.linY t a b i + e i * D.linX t a b i)) := by
  simp only [eqs,u_add,v_add,System.top,System.model,Model.front,linX,linY,
    mulVec_add,D.affine,map_add,Pi.add_apply,Pi.sub_apply,mul_add,add_pow_char]
  ring

end Form

end TwistCompatibility.Elliptic.SharpCounts
