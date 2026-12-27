import TranscendentalK3AndEtaleBrauerObstructions.TkePencil
import TranscendentalK3AndEtaleBrauerObstructions.TkeFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Pencil
variable {F : Type*} [Field F]

def labels (c r : F) : Fin 5 → F :=
  ![0,1,1/2,(c+2*r)/(1+c+2*r),(c-2*r)/(1+c-2*r)]

def safe (a b : F) : Prop :=
  a ≠ b ∧ (a-b)^2+4 ≠ 0 ∧ (8+a)*(8+b) ≠ 1 ∧
    (10+a)*(10+b) ≠ 1 ∧ (12+a)*(12+b) ≠ 1

theorem safe.rev {a b : F} (h : safe a b) : safe b a := by
  unfold safe
  rw [sub_sq_comm b a,mul_comm (8+b),mul_comm (10+b),mul_comm (12+b)]
  exact ⟨h.1.symm,h.2⟩

def Good (L : Fin 5 → F) := ∀ i j, i ≠ j → safe (L i) (L j)

theorem Good.injective {L : Fin 5 → F} (h : Good L) : Function.Injective L := by
  intro i j e
  by_contra ne
  exact (h i j ne).1 e

theorem ramification [CharZero F] {x y T : F} (e : y^2 = x^3+x) (nx : x ≠ 0)
    (et : T*x=x^2+10*x+1) (d : y*(2*x+10-T) = 0) :
    T = 8 ∨ T = 10 ∨ T = 12 := by
  rcases mul_eq_zero.mp d with z|z
  · right; left
    apply mul_right_cancel₀ nx
    rw [et]
    have hx : x^2+1=0 := by
      apply (mul_eq_zero.mp (show x*(x^2+1)=0 from ?_)).resolve_left nx
      rw [z] at e
      linear_combination -e
    linear_combination hx
  have hx : (x-1)*(x+1)=0 := by linear_combination x*z+et
  rcases mul_eq_zero.mp hx with a|a
  · right; right; linear_combination 2*a-z
  · left; linear_combination 2*a-z

theorem noCritical [CharZero F] {L W : Fin 5 → F} (h : Good L) {x y T l m : F}
    (e : y^2=x^3+x) (nx : x ≠ 0) (et : T*x=x^2+10*x+1)
    (k : Critical L W T 1 l m)
    (d : y*(2*x+10-T)*(∑ i, (l+m*L i)*W i) = 0) : False := by
  have q := ramification e nx et
    ((mul_eq_zero.mp d).resolve_right (k.transverse h.injective (fun i j g => (h i j g).2.1)))
  obtain ⟨i,j,ne,hi,hj⟩ := k.pair
  have c := k.collision h.injective ne hi hj
  simp only [A,one_mul,one_pow] at c
  obtain ⟨u,v,w⟩ := (h i j ne).2.2
  rcases q with rfl|rfl|rfl
  · exact u c
  · exact v c
  · exact w c

theorem poles {L W : Fin 5 → F} (h : Good L) {l m : F} (k : Critical L W 1 0 l m) :
    False := k.finite h.injective rfl

end Pencil
end TranscendentalK3AndEtaleBrauerObstructions
