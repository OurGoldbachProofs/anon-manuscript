import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DegreeTransfer

theorem stepCount (i : ℝ) : 2*(2*(2*i)+1)=8*i+2 := by ring

theorem oldLoss (m : ℝ) (h : m=2*(4*2+1)) :
    m+1+2*(2*m+1)+1+1=95 := by linarith

theorem newLoss (m : ℝ) (h : m=2*(4*0+1)) :
    m+2*(2*m)+1=11 := by linarith

theorem endpointDiscard (V E D T : ℝ)
    (hv : 0 < V) (hd : 0 ≤ D) (he : V*D ≤ E)
    (ht : T ≤ V^2*(D^2/(8*V))) :
    T ≤ E*D/8 := by
  have he' : V^2*(D^2/(8*V))=V*D*D/8 := by field_simp
  rw [he'] at ht
  linarith [mul_le_mul_of_nonneg_right he hd]

theorem layerGrowth (v g t : ℝ) (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : g ≤ t) :
    v*g^3 ≤ v*t^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg ht _) hv

noncomputable def rotationCost (u w d s e p x : ℝ) : ℝ :=
  -4/5+6*u+10*s-8*e-11*p-3*x+5*w/2-2*d

theorem coarseLimit (u w d s e p x : ℝ) (hu : u+w ≤ 1/20)
    (hd : -4*w ≤ 3*d) (hs : s ≤ u) (he : 0 ≤ e)
    (hp : 0 ≤ p) (hx : 0 ≤ x) :
    rotationCost u w d s e p x ≤ -65*w/6 := by
  unfold rotationCost
  linarith

theorem criticalValues (u w d s e p x : ℝ) (hu : u+w ≤ 1/20)
    (hw : 0 ≤ w) (hd : -4*w ≤ 3*d) (hs : s ≤ u) (he : 0 ≤ e)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hr : 0 ≤ rotationCost u w d s e p x) :
    w = 0 ∧ d = 0 ∧ u=1/20 ∧ s=u ∧ e=0 ∧ p=0 ∧ x=0 := by
  unfold rotationCost at hr
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem fiveSlots (u w d s e p x t r : ℝ) (hu : u+w ≤ 1/20+3*t)
    (hw : t-r ≤ w) (hd : -4*w+4*t-r ≤ 3*d)
    (hs : s ≤ u-2*t+r) (he : 2*t-r ≤ e)
    (hp : t-r ≤ p) (hx : 0 ≤ x) :
    rotationCost u w d s e p x + 11*t ≤ -3*t/2+81*r/2 := by
  unfold rotationCost
  linarith

theorem excludesPeak (u w d s e p x t r : ℝ) (hu : u+w ≤ 1/20+3*t)
    (hw : t-r ≤ w) (hd : -4*w+4*t-r ≤ 3*d)
    (hs : s ≤ u-2*t+r) (he : 2*t-r ≤ e)
    (hp : t-r ≤ p) (hx : 0 ≤ x) (hr : 28*r < t) (ht : 0 < t) :
    rotationCost u w d s e p x+11*t+r < 0 := by
  linarith only [hr,ht,fiveSlots u w d s e p x t r hu hw hd hs he hp hx]

end DegreeTransfer

#print axioms DegreeTransfer.stepCount
#print axioms DegreeTransfer.oldLoss
#print axioms DegreeTransfer.newLoss
#print axioms DegreeTransfer.endpointDiscard
#print axioms DegreeTransfer.layerGrowth
#print axioms DegreeTransfer.coarseLimit
#print axioms DegreeTransfer.criticalValues
#print axioms DegreeTransfer.fiveSlots
#print axioms DegreeTransfer.excludesPeak
