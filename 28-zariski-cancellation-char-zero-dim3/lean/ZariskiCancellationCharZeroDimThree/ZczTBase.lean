import ZariskiCancellationCharZeroDimThree.ZczPresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

/-- Total family in the order P, X, Y, Z, T. -/
def eqR : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 -
    (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 4 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1)

/-- Central fiber in the order x, y, z, t. -/
def eqB : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 3 ^ 3)

abbrev R := Charts.Hyp (eqR k)
abbrev B := Charts.Hyp (eqB k)

def P : R k := Charts.coord (eqR k) 0
def X : R k := Charts.coord (eqR k) 1
def Y : R k := Charts.coord (eqR k) 2
def Z : R k := Charts.coord (eqR k) 3
def T : R k := Charts.coord (eqR k) 4

def x : B k := Charts.coord (eqB k) 0
def y : B k := Charts.coord (eqB k) 1
def z : B k := Charts.coord (eqB k) 2
def t : B k := Charts.coord (eqB k) 3

theorem evalR {S : Type} [CommRing S] [Algebra k S] (v : Fin 5 → S) :
    MvPolynomial.aeval v (eqR k) = 0 ↔
      v 1 ^ 2 * v 3 = v 2 ^ 2 + v 4 ^ 3 + v 0 * v 1 := by
  simp only [eqR, map_sub, map_mul, map_add, map_pow, MvPolynomial.aeval_X, sub_eq_zero]

theorem evalB {S : Type} [CommRing S] [Algebra k S] (v : Fin 4 → S) :
    MvPolynomial.aeval v (eqB k) = 0 ↔ v 0 ^ 2 * v 2 = v 1 ^ 2 + v 3 ^ 3 := by
  simp only [eqB, map_sub, map_mul, map_add, map_pow, MvPolynomial.aeval_X, sub_eq_zero]

theorem relR : X k ^ 2 * Z k = Y k ^ 2 + T k ^ 3 + P k * X k :=
  (evalR k (S := R k) (Charts.coord (eqR k))).mp (Charts.vanishes _)

theorem relB : x k ^ 2 * z k = y k ^ 2 + t k ^ 3 :=
  (evalB k (S := B k) (Charts.coord (eqB k))).mp (Charts.vanishes _)

variable {S : Type} [CommRing S] [Algebra k S]

def mkR (p a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3 + p * a) : R k →ₐ[k] S :=
  Charts.atPoint ![p,a,b,c,d] ((evalR k _).mpr h)

def mkB (a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3) : B k →ₐ[k] S :=
  Charts.atPoint ![a,b,c,d] ((evalB k _).mpr h)

theorem extR {f g : R k →ₐ[k] S} (hp : f (P k) = g (P k))
    (hx : f (X k) = g (X k)) (hy : f (Y k) = g (Y k))
    (hz : f (Z k) = g (Z k)) (ht : f (T k) = g (T k)) : f = g := by
  apply Charts.extHyp
  intro i
  fin_cases i
  · exact hp
  · exact hx
  · exact hy
  · exact hz
  · exact ht

theorem extB {f g : B k →ₐ[k] S}
    (hx : f (x k) = g (x k)) (hy : f (y k) = g (y k))
    (hz : f (z k) = g (z k)) (ht : f (t k) = g (t k)) : f = g := by
  apply Charts.extHyp
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact ht

@[simp] theorem mkR_P (p a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3 + p * a) :
    mkR k p a b c d h (P k) = p :=
  Charts.atPoint_coord ![p,a,b,c,d] ((evalR k _).mpr h) 0

@[simp] theorem mkR_X (p a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3 + p * a) :
    mkR k p a b c d h (X k) = a :=
  Charts.atPoint_coord ![p,a,b,c,d] ((evalR k _).mpr h) 1

@[simp] theorem mkR_Y (p a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3 + p * a) :
    mkR k p a b c d h (Y k) = b :=
  Charts.atPoint_coord ![p,a,b,c,d] ((evalR k _).mpr h) 2

@[simp] theorem mkR_Z (p a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3 + p * a) :
    mkR k p a b c d h (Z k) = c :=
  Charts.atPoint_coord ![p,a,b,c,d] ((evalR k _).mpr h) 3

@[simp] theorem mkR_T (p a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3 + p * a) :
    mkR k p a b c d h (T k) = d :=
  Charts.atPoint_coord ![p,a,b,c,d] ((evalR k _).mpr h) 4

@[simp] theorem mkB_x (a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3) :
    mkB k a b c d h (x k) = a :=
  Charts.atPoint_coord ![a,b,c,d] ((evalB k _).mpr h) 0

@[simp] theorem mkB_y (a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3) :
    mkB k a b c d h (y k) = b :=
  Charts.atPoint_coord ![a,b,c,d] ((evalB k _).mpr h) 1

@[simp] theorem mkB_z (a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3) :
    mkB k a b c d h (z k) = c :=
  Charts.atPoint_coord ![a,b,c,d] ((evalB k _).mpr h) 2

@[simp] theorem mkB_t (a b c d : S) (h : a ^ 2 * c = b ^ 2 + d ^ 3) :
    mkB k a b c d h (t k) = d :=
  Charts.atPoint_coord ![a,b,c,d] ((evalB k _).mpr h) 3

def spec : R k →ₐ[k] B k :=
  mkR k 0 (x k) (y k) (z k) (t k) (by rw [zero_mul, add_zero, relB])

@[simp] theorem spec_P : spec k (P k) = 0 := by rw [spec, mkR_P]
@[simp] theorem spec_X : spec k (X k) = x k := by rw [spec, mkR_X]
@[simp] theorem spec_Y : spec k (Y k) = y k := by rw [spec, mkR_Y]
@[simp] theorem spec_Z : spec k (Z k) = z k := by rw [spec, mkR_Z]
@[simp] theorem spec_T : spec k (T k) = t k := by rw [spec, mkR_T]

end

end ZariskiCancellationCharZeroDimThree.Rees
