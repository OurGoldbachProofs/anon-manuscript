module
public import DilationCore

@[expose] public section
namespace ArcIncidence

theorem four_equal :
    let a : ℝ := 1/2
    let n : ℝ := 5/4
    let g : ℝ := 3/4
    let W : ℝ := 5/4
    let c : ℝ := 1
    2*a=2*W-2+a ∧ W-g=a ∧
    2*(W-g+a) = c+max (W-g+a) (2*(W-g)) ∧
    c=W-g+a ∧ n+2*a=n+a+(W-g) ∧
    n+2*(3-1/4)-2=19/4 ∧ n=2-5/4+1/2 ∧ n+a-(2-a)=1/4 := by
  norm_num

theorem product_steps {k : ℝ} (hk : 2 ≤ k) :
    k*(3/4)-5/4 ≤ 3*k*(1/2)-5/2 ∧
    (3*k*(1/2)-5/2)-(k*(3/4)-5/4) ≥ 1/4 := by constructor <;> linarith

theorem necessary_gain {L : ℝ} :
    (5/4+2*L < (2:ℝ)-1/2 ↔ L < 1/8) ∧
    (5/4+2*L < (2:ℝ) ↔ L < 3/8) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem below_threshold {L H z w : ℝ} (hl : L < 1/8)
    (hz : z ≤ 5/4+2*L) (hd : H ≤ L) (lo : 5/4 ≤ w) (hi : w ≤ z) :
    z < 3/2 ∧ 2*H-3/4+z-w+2*max 0 (2*w-3) < 0 := by
  rw [max_eq_left (show 2*w-3 ≤ 0 by linarith)]
  constructor <;> linarith

theorem half_rejected {F g : ℝ} (hf : F ≤ 1/3) (hg : 2/3 ≤ g) :
    ¬ (g ≤ 1/2 ∨ 1/2+1/2 ≤ 2*F ∨ 1+1/2 ≤ 3*F) := by
  rintro (h|h|h) <;> linarith

theorem third_plateau :
    let a : ℝ := 2/3
    let t : ℝ := 1/2
    let d : ℝ := t
    let x : ℝ := 1/3
    let k := 3*a-2+t
    let g := 1-x+d-t
    g=a ∧ d+3-x=2*(2-a)+k ∧ 1+x-d=2-t-a ∧
    5-(x+t-d)=14/3 ∧ (3/4-1+2/3:ℝ)=5/12 := by norm_num

theorem cone_hit {t : ℝ} (he : t ≤ 2/9) :
    let s := 1/20-t/8
    let u := t/2+s
    let H := 2*u+2*s
    let z := 6/5-t/2+5*s+u
    0 ≤ s ∧ 1/5+t/2+s ≤ 1/3 ∧
    2*H+4*z-2*(2-t+2/5)-2*(2/5)=4/5-t/2-s+u := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- A prefix can be kept or joined to the last slot. -/
theorem coupled_hit {t s a J x u v H z : ℝ}
    (lo : 1/10 ≤ t) (hi : t ≤ 2/9) (gap : s=1/20-t/8)
    (short : a=2/5-s/2) (extra : J=5*s/2)
    (height : x=1/5+s) (loss : u=t/2) (label : v=5*s/4)
    (edges : H=2*u+2*v) (pairs : z=1+x+2*u-t+4*v) :
    5*a+J=2 ∧ a+J=2/5+2*s ∧ 2*a=1-x ∧ v ≤ u ∧
    2*a+u < 1 ∧ u+v < a ∧ a-u+(a-v)=2*a-u+v-2*v ∧
    v=x-1/5-(a-2/5)/2 ∧ v ≤ x-1/5+a+(a+J)-4/5 ∧
    2*z-(2-t+a)-a ≥ 0 ∧ 2*H-(1-x)+2*(2*z-(2-t+a)-a)=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem projection_order {r k : ℝ} (proj : 1 ≤ r) (steps : 2 ≤ k) :
    let n : ℝ := 5/4
    let D := 1-(r-1)/4
    let A := 2+(r-1)/2
    2*(n+r/2+1/2)-(n+r/2+(r-1)*(n-1)) = n+r/2+D ∧
    3-A-(2*D-n)=1/4 ∧ 1/4 ≤ 3*k/2-A-(k*D-n) := by
  dsimp
  have hp := mul_nonneg (sub_nonneg.mpr proj) (sub_nonneg.mpr steps)
  exact ⟨by ring,by ring,by linarith⟩

/-- All exponents in this example are in units of one forty-fifth. -/
theorem joint_target :
    let a : ℝ := 18
    let z : ℝ := 68
    let ν : ℝ := 68
    let m : ℝ := 50
    let E : ℝ := 14
    let n : ℝ := 32
    let C : ℝ := 58
    let cap := ν-n
    cap=m-E ∧ C+n+2*m-E=ν+max (C+m) (2*m) ∧
    2*28=2*max 0 (2*ν-90-2*a)+n+2*(4*a-ν)-(4*a-z) ∧
    36+52+2*28=C+ν-cap+max a (2*a-cap/2)+n+4*a-2*ν+z ∧
    C+n=90 ∧ C+n < 54+max (2*ν-90) (ν-45) := by
  norm_num

theorem four_lift :
    let a : ℝ := 1/2
    let W : ℝ := 5/4
    let g : ℝ := 3/4
    let n : ℝ := 5/4
    n+4*a=13/4 ∧ a+2*a-W=1/4 ∧
    a+W+2*a-g+(a+2*a-W)=4*a+1/4 ∧
    3-1/4-2*(2-2*a) < 3*(2*a)-2 ∧ n+3-(2*n+a) < 2 := by
  norm_num

#print axioms four_equal
#print axioms product_steps
#print axioms necessary_gain
#print axioms below_threshold
#print axioms half_rejected
#print axioms third_plateau
#print axioms cone_hit
#print axioms coupled_hit
#print axioms projection_order
#print axioms joint_target
#print axioms four_lift
end ArcIncidence
