import ZariskiCancellationCharZeroDimThree.ZczMDrop

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

def triple (v a b c : R) : Fin 4 → R :=
  let s := b-a*(a-v)
  fun i => if i = 0 then 1 else if i = 1 then s
    else if i = 2 then a-s^2-v else c-s*a

theorem triple_eq (v d a b c : R) (h : a*b = c*(c+1)+d) :
    let s := b-a*(a-v)
    let f := a-s^2-v
    let j := c-s*a
    let x := s^2+v+1^2*f
    x^2*f-(1+2*s*x)*j-1^2*j^2-1*d = 0 := by
  dsimp only
  rw [← sub_eq_iff_eq_add'.mpr h]
  ring

def point (v d : k) (a b c : R) (h : a*b = c*(c+1)+algebraMap k R d) :
    Tube v d →ₐ[k] R :=
  Charts.cylPoint (h := equation k v d) (triple (algebraMap k R v) a b c)
    ((evaluate v d _).trans (triple_eq _ _ _ _ _ h)) 0

theorem point_p (v d : k) (a b c : R) (h : a*b = c*(c+1)+algebraMap k R d) :
    point v d a b c h (P v d) = 1 := by
  rw [point,P,Charts.cylPoint_base]
  rfl

theorem point_x (v d : k) (a b c : R) (h : a*b = c*(c+1)+algebraMap k R d) :
    point v d a b c h (X v d) = a := by
  rw [X,map_add,map_add,AlgHom.commutes]
  simp [point,P,S,F,triple]

theorem point_z (v d : k) (a b c : R) (h : a*b = c*(c+1)+algebraMap k R d) :
    point v d a b c h (Z v d) = c := by
  rw [Z,map_add,map_mul,map_mul,map_pow,point_p,point_x]
  simp [point,S,J,triple]

end

end ZariskiCancellationCharZeroDimThree.Compression
