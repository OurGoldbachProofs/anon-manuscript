import Char2Symplectic.Occurrences

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Critical
open Matrix PosOneInThreeSat

variable {K : Type} [Field K]
abbrev Six := Fin 6
abbrev Twelve := Six ⊕ Six

def dataBlock (u t : K) : Matrix Six Six K :=
  !![u-1,0,0,0,u*t,u*t;
     0,1,0,-u,u*t,u*(t-1);
     0,0,u-1,0,u*t,u*(t-1);
     0,-u,0,1,u*t,u*t;
     u*(1-t),u*(1-t),u*(1-t),u*(1-t),u-1,0;
     u*(1-t),-u*t,-u*t,u*(1-t),0,1]

def update (x y z : K) : Matrix Six Six K := diagonal ![x,-x,y,-y,z,-z]

def gate (u t x y z : K) : Matrix Twelve Twelve K :=
  fromBlocks (update x y z) 1 1 (-dataBlock u t)

def core (u t x y z : K) : Matrix Six Six K :=
  !![1+(u-1)*x,0,0,0,x*(u*t),x*(u*t);
     0,1-x,0,x*u,-x*(u*t),-x*(u*(t-1));
     0,0,1+(u-1)*y,0,y*(u*t),y*(u*(t-1));
     0,y*u,0,1-y,-y*(u*t),-y*(u*t);
     z*(u*(1-t)),z*(u*(1-t)),z*(u*(1-t)),z*(u*(1-t)),1+(u-1)*z,0;
     -z*(u*(1-t)),z*(u*t),z*(u*t),-z*(u*(1-t)),0,1-z]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem coreDet (u t x y z : K) :
    (core u t x y z).det =
      (1+(u-1)*x)*(1+(u-1)*y)*(1+(u-1)*z)*
      ((1-x)*(1-y)*(1-z)-u^2*x*y*(1-z)-u^3*x*y*z) := by
  unfold core Six
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem coreEq (u t x y z : K) :
    1 + update x y z * dataBlock u t = core u t x y z := by
  ext i j
  unfold Six at i j
  fin_cases i <;> fin_cases j <;>
    simp [update,dataBlock,core,diagonal_mul] <;> ring

theorem gateGood (u t x y z : K) :
    (gate u t x y z).det ≠ 0 ↔ (core u t x y z).det ≠ 0 := by
  let E : Matrix Twelve Twelve K := fromBlocks 0 1 1 0
  have e : E * E = 1 := by simp [E,fromBlocks_multiply]
  have d : E.det ≠ 0 := by
    intro hd
    have he := congrArg det e
    simp [hd] at he
  have em : (gate u t x y z).det ≠ 0 ↔ (gate u t x y z * E).det ≠ 0 := by
    rw [det_mul,mul_ne_zero_iff,and_iff_left d]
  rw [em]
  simp [gate,E,fromBlocks_multiply,det_fromBlocks_one₂₂,coreEq]

def allowed (w x : K) : Prop := x = 0 ∨ x = 1 ∨ x = w

def truth (x y z : K) : Prop :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ (z = 0 ∨ z = 1))

theorem gateTruth {w x y z : K} (hw : w ≠ 0) (hw' : w ≠ 1) (t : K)
    (hx : allowed w x) (hy : allowed w y) (hz : allowed w z) :
    (gate (1-w⁻¹) t x y z).det ≠ 0 ↔ truth x y z := by
  have hu : 1-w⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hw'))
  have hv : 1 + -w⁻¹ ≠ 0 := by rw [← sub_eq_add_neg]; exact hu
  rw [gateGood,coreDet]
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;> simp [truth,hw,hw',hu,hv]

theorem dataStar (u t : K) (σ : K →+* K) (hu : σ u = u) (ht : σ t = 1-t) (i j : Six) :
    σ (dataBlock u t j i) = dataBlock u t i j := by
  unfold Six at i j
  fin_cases i <;> fin_cases j <;> simp [dataBlock,hu,ht] <;> ring

theorem gateStar (u t x y z : K) (σ : K →+* K) (hu : σ u = u) (ht : σ t = 1-t)
    (hx : σ x = x) (hy : σ y = y) (hz : σ z = z) (i j : Twelve) :
    σ (gate u t x y z j i) = gate u t x y z i j := by
  rcases i with i|i <;> rcases j with j|j
  · by_cases h : i = j
    · subst j
      unfold Six at i
      fin_cases i <;> simp [gate,update,hx,hy,hz]
    · simp [gate,update,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]
  · by_cases h : i = j <;> simp [gate,h,Ne.symm]
  · by_cases h : i = j <;> simp [gate,h,Ne.symm]
  · simp [gate,dataStar u t σ hu ht]

end Char2Symplectic.Critical
