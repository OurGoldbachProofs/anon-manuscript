module
public import LocalGeometry

@[expose] public section
namespace DilationWindows

/-- If the two first images are closer than one rational step, they agree. -/
theorem step_unique {a b j D : ℤ} (lo : -1 < a-b-D*j)
    (hi : a-b-D*j < 1) : a-b = D*j := by omega

theorem exact_images {p q s i j m n D k : ℤ}
    (hit : p*i-q*j=D*k) :
    p*(s*i-D*m)-q*(s*j-D*n) = D*(s*k-p*m+q*n) := by
  calc
    _ = s*(p*i-q*j)-D*(p*m-q*n) := by ring
    _ = _ := by rw [hit]; ring

theorem angle_multiplicity {p i q k x y u v : ℤ}
    (inv : u*q+v*k=1) (hx : p*i-q*x=k*y) :
    x-u*p*i=k*(v*x-u*y) := by
  calc
    _ = (u*q+v*k)*x-u*p*i := by rw [inv, one_mul]
    _ = k*(v*x)-u*(p*i-q*x) := by ring
    _ = _ := by rw [hx]; ring

theorem raw_cost {c n : ℝ} (cells : c=5/4) (labels : n=1/2) :
    c+2*n+(c-1)=5/2 ∧ c+2*n=9/4 ∧ 9/4 < (19:ℝ)/8 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem critical_loss {L : ℝ} : 5/4+2*L < 3/2 ↔ L < 1/8 := by
  constructor <;> intro h <;> linarith

theorem three_slots {t s : ℝ} (lo : 2/9 ≤ t) (hi : t ≤ 1/2)
    (hs : 0 ≤ s) (small : s ≤ 1/12) :
    let n := 4/3-t-s
    let b := (2:ℝ)/3
    let W := (2-t+b)/2
    n ≤ 2-t-b ∧ n > 0 ∧ 2*b > W ∧ W > 2-t-b ∧
      2*b = 2*W-(2-t)+W-b+(2*b-W) ∧
      t+3-1/3 = 2*(2-b)+(3*b-2+t) ∧
      (4/3-b)*2 = 2-b ∧
      n+b-(2-t-b)=b-s ∧
      (2-t)+n+2*(t+2*(4/3)-2)=5-(1/3+s) := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem spectrum_edge {j b : ℝ} (hb : b ≤ 1)
    (ht : 1/9 ≤ j → b+j ≤ 1+1/3-2*j) :
    b+j ≤ 10/9 := by
  rcases le_total j (1/9) with h|h
  · linarith
  · linarith [ht h]

theorem incidence_endpoint :
    (58:ℝ)+32=90 ∧ (68:ℝ)+54-90=32 ∧ (58:ℝ)+68-90=36 ∧
    (58:ℝ)+32+2*50-14=68+(58+50) ∧ (58:ℝ)>50 ∧
    (36:ℝ)+2*(43-36)=50 := by norm_num

theorem common_threshold {t w u a : ℝ} (tw : t=w+u)
    (hw : w=2/45) (hu : u=w) (ha : a=2/5) :
    2*(4*u)+4*(6/5+w+6*u)-4-4*a = 4/5-t+2*u ∧
    6/5+w+6*u < 4*a ∧ 1/5+2/5-t/2 = 5/9 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- A common primitive denominator in two inverse images lifts again. -/
theorem inverse_pair {s t j k q x y i u v : ℤ}
    (inv : u*s+v*t=1) (grid : s*k-j=t*i) (meet : s*x-t*y=j*q) :
    ∃ a : ℤ, x-q*k=t*a := by
  refine ⟨u*(y-q*i)+v*(x-q*k), ?_⟩
  have h : s*(x-q*k)=t*(y-q*i) := by
    calc
      _ = s*x-t*y-q*(s*k-j)-q*j+t*y := by ring
      _ = t*(y-q*i) := by rw [grid, meet]; ring
  calc
    _ = (u*s+v*t)*(x-q*k) := by rw [inv, one_mul]
    _ = u*(s*(x-q*k))+v*t*(x-q*k) := by ring
    _ = t*(u*(y-q*i)+v*(x-q*k)) := by rw [h]; ring

theorem early_height {l v b : ℝ}
    (lo : l ≤ v) (hi : v ≤ 54) (hb : 0 ≤ b)
    (lift : 124 ≤ (54-b)+max 0 (l+v-90)+(v-2)+(54-v)) :
    l=54 ∧ v=54 ∧ b=0 := by
  rcases le_total 0 (l+v-90) with h|h
  · rw [max_eq_right h] at lift
    refine ⟨?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h] at lift
    linarith

theorem inverse_energy {d s t E : ℝ} (diag : d ≤ 54+18-2+18)
    (same : s ≤ 52+2*18) (tall : t ≤ max 0 (2*54-90-18))
    (split : E ≤ max d (s+t)) : E ≤ 88 := by
  norm_num at tall
  rcases le_max_iff.mp split with h|h <;> linarith

theorem early_denominators {C F G : ℝ} (cap : C ≤ 54)
    (left : F ≤ C+34+2*18) (right : G ≤ 88)
    (mix : 124 ≤ max (2*18-54+52+88) (18+(F+G)/2)) :
    C=54 ∧ F=124 ∧ G=88 := by
  rcases le_max_iff.mp mix with h|h
  · linarith
  · refine ⟨?_,?_,?_⟩ <;> linarith

theorem mixed_diagonal {T w u v J A B : ℝ}
    (height : T=w+u) (sat : v=u) (slots : J= -4*A) (same : A=B)
    (price : 4 ≤ T+34*w+22*u+20*v-26*J-2*A-12*B) :
    4 ≤ 35*T+8*u+90*B := by linarith

theorem last_plateau {T w : ℝ}
    (mix : 4 ≤ 43*T+22*w)
    (diag : 8/5 ≤ 31*T-82*w/3) :
    542/6965 ≤ T := by linarith

theorem last_line {T w η : ℝ}
    (mix : 4 ≤ 43*T+22*w)
    (diff : 4/5-2*η ≤ 14*T-25*w/2) :
    (676-440*η)/8455 ≤ T := by linarith

theorem knots :
    let a := (104:ℝ)/29755
    let b := (48:ℝ)/12685
    let c := (8:ℝ)/1835
    let d := (1:ℝ)/205
    let e := (69:ℝ)/13930
    let f := (1143:ℝ)/27860
    (4-35*a)/45 = (12-746*a)/109 ∧
    (12-746*b)/109 = (36-2060*b)/335 ∧
    (36-2060*c)/335 = (4-196*c)/39 ∧
    (4-196*d)/39 = (4-132*d)/43 ∧
    (4-132*e)/43 = 542/6965 ∧
    (676-440*f)/8455 = 542/6965 ∧
    (1:ℝ)/4+2/5-(654/8455)/2 = 4135/6764 ∧
    (365:ℝ)/596 - 4135/6764 = 275/251959 := by norm_num

#print axioms step_unique
#print axioms exact_images
#print axioms angle_multiplicity
#print axioms raw_cost
#print axioms critical_loss
#print axioms three_slots
#print axioms spectrum_edge
#print axioms incidence_endpoint
#print axioms common_threshold
#print axioms inverse_pair
#print axioms early_height
#print axioms inverse_energy
#print axioms early_denominators
#print axioms mixed_diagonal
#print axioms last_plateau
#print axioms last_line
#print axioms knots

end DilationWindows
