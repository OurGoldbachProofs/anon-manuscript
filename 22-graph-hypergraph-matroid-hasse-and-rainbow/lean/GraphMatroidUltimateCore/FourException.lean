import GraphMatroidApexCore.Four

namespace GraphMatroidUltimate
open GraphMatroidApex

variable {F : Type*} [Field F] [CharP F 2]

def fourZeros (a b c d : Quad F) : Prop :=
  weight a b c d = 0 ∧
  weight a b d c = 0 ∧
  weight a c b d = 0 ∧
  weight a c d b = 0 ∧
  weight a d b c = 0 ∧
  weight a d c b = 0 ∧
  weight b a c d = 0 ∧
  weight b a d c = 0 ∧
  weight b c a d = 0 ∧
  weight b c d a = 0 ∧
  weight b d a c = 0 ∧
  weight b d c a = 0 ∧
  weight c a b d = 0 ∧
  weight c a d b = 0 ∧
  weight c b a d = 0 ∧
  weight c b d a = 0 ∧
  weight c d a b = 0 ∧
  weight c d b a = 0 ∧
  weight d a b c = 0 ∧
  weight d a c b = 0 ∧
  weight d b a c = 0 ∧
  weight d b c a = 0 ∧
  weight d c a b = 0 ∧
  weight d c b a = 0

theorem fourCubic (t x y z : F) (ht : t^2+t+1=0) :
    volume ![1,0,0,0] ![x,1,1,1] ![y,1,t,t^2] ![z,1,t^2,t] = (1:F) ∧
    fourZeros ![1,0,0,0] ![x,1,1,1] ![y,1,t,t^2] ![z,1,t^2,t] := by
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have t3 : t^3 = 1 := by linear_combination (t-1)*ht
  have t4 : t^4 = t := by rw [pow_succ,t3,one_mul]
  constructor
  · simp [volume]
    linear_combination -t4 + 3*ht - (3*t+2)*h
  · simp only [fourZeros, weight, h, zero_mul, mul_zero, one_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    have hn (w : F) : -w = w := by linear_combination -w*h
    have sq : t^2*t^2 = t := by rw [← pow_add]; exact t4
    have hh (w : F) : w+w=0 := by linear_combination w*h
    have tt : t*t=t^2 := (pow_two _).symm
    simp [sub_eq_add_neg,hn,sq,tt,hh]

    
end GraphMatroidUltimate
