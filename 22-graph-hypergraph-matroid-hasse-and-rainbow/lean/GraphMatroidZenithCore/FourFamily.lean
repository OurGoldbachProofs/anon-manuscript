import GraphMatroidZenithCore.FourCorner
import GraphMatroidZenithCore.FourChart0
import GraphMatroidZenithCore.FourChart1
import GraphMatroidZenithCore.FourChart2
import GraphMatroidZenithCore.FourChart3
import GraphMatroidZenithCore.FourChart4
import GraphMatroidZenithCore.FourChart5
import GraphMatroidZenithCore.FourChart6
import GraphMatroidZenithCore.FourChart7
import GraphMatroidZenithCore.FourChart8

namespace GraphMatroidZenith
open GraphMatroidApex

variable {F : Type*} [Field F] [CharP F 2]

def fSample (t u x y z : F) : FBlock F :=
  ![![1,u,0,0], ![x,1,1,1], ![y,1,t,t^2], ![z,1,t^2,t]]

def fReverse (t u x y z : F) : FBlock F :=
  ![![1,x,y,z], ![u,1,1,1], ![0,1,t,t^2], ![0,1,t^2,t]]

omit [CharP F 2] in
theorem fAnySide (tr : Bool) (t u x y z : F) (ht : t^2+t+1=0)
    (h₁ : fVol (fSample t u x y z) ≠ 0 → fSpan (fSample t u x y z))
    (h₂ : fVol (fReverse t u x y z) ≠ 0 → fSpan (fReverse t u x y z)) :
    fSide tr (fSample t u x y z) := by
  intro hv _
  refine ⟨⟨t,ht⟩,?_⟩
  cases tr
  · exact h₁ hv
  · have h : fReverse t u x y z = fTranspose (fSample t u x y z) := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h] at h₂
    exact h₂ (by rwa [fVol_transpose])

omit [CharP F 2] in
theorem fSlide (tr : Bool) (t u x y z k : F) (hk : k ≠ 0)
    (h : fSide tr (fSample t (k⁻¹*u) (k*x) (k*y) (k*z))) :
    fSide tr (fSample t u x y z) := by
  apply fSide_diag _ _ ![k,1,1,1] (by intro i; fin_cases i <;> simp [hk])
  apply fSide_scale _ _ ![k⁻¹,1,1,1] (by intro i; fin_cases i <;> simp [hk])
  have he : fScale (fDiag (fSample t u x y z) ![k,1,1,1]) ![k⁻¹,1,1,1] =
      fSample t (k⁻¹*u) (k*x) (k*y) (k*z) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [fScale,fDiag,fSample,hk]
  rwa [he]

theorem fPlane (tr : Bool) (t x y z : F) (ht : t^2+t+1=0) :
    fSide tr (fSample t 0 x y z) := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      by_cases hz : z = 0
      · subst z
        exact fAnySide tr t _ _ _ _ ht (fChart0 t ht) (fChart0 t ht)
      apply fSlide tr _ _ _ _ _ z⁻¹ (inv_ne_zero hz)
      rw [mul_zero,mul_zero,inv_mul_cancel₀ hz]
      exact fAnySide tr t _ _ _ _ ht (fChart3 t ht) (fChart6 t ht)
    apply fSlide tr _ _ _ _ _ y⁻¹ (inv_ne_zero hy)
    rw [mul_zero,mul_zero,inv_mul_cancel₀ hy]
    exact fAnySide tr t _ _ _ _ ht (fChart2 t _ ht) (fChart5 t _ ht)
  apply fSlide tr _ _ _ _ _ x⁻¹ (inv_ne_zero hx)
  rw [mul_zero,inv_mul_cancel₀ hx]
  exact fAnySide tr t _ _ _ _ ht (fChart1 t _ _ ht) (fChart4 t _ _ ht)

theorem fLineA (t x : F) (ht : t^2+t+1=0) (hx : x ≠ 0) :
    fGoal (fSample t 1 x x x) := by
  apply fGoal_move _ (fPerm 9)
  apply fGoal_diag _ ![x⁻¹,1,1,1] (by intro i; fin_cases i <;> simp [hx])
  apply fGoal_scale _ ![1,1,1,x] (by intro i; fin_cases i <;> simp [hx])
  have h : fScale (fDiag (fMove (fSample t 1 x x x) (fPerm 9)) ![x⁻¹,1,1,1]) ![1,1,1,x] =
      ![![1,1,1,1],![1,1,t,t^2],![1,1,t^2,t],![1,x,0,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [fScale,fDiag,fMove,fPerm,fRow,fSample,hx]
  rw [h]
  exact fun hv _ => ⟨⟨t,ht⟩, fChart7 t x ht hv⟩

theorem fLineB (t x : F) (ht : t^2+t+1=0) (hx : x ≠ 0) :
    fGoal (fTranspose (fSample t 1 x x x)) := by
  apply fGoal_move _ (fPerm 6)
  apply fGoal_coord _ (fPerm 9)
  apply fGoal_scale _ ![1,x⁻¹,1,1] (by intro i; fin_cases i <;> simp [hx])
  have h : fScale (fCoord (fMove (fTranspose (fSample t 1 x x x)) (fPerm 6))
      (fPerm 9)) ![1,x⁻¹,1,1] =
      ![![1,1,1,1],![1,1,1,x⁻¹],![1,t,t^2,0],![1,t^2,t,0]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [fScale,fCoord,fMove,fPerm,fRow,fTranspose,fSample,hx]
  rw [h]
  exact fun hv _ => ⟨⟨t,ht⟩, fChart8 t x⁻¹ ht hv⟩

theorem fLine (tr : Bool) (t x : F) (ht : t^2+t+1=0) :
    fSide tr (fSample t 1 x x x) := by
  by_cases hx : x = 0
  · subst x
    exact fAnySide tr t _ _ _ _ ht (fChart4 t 0 0 ht) (fChart1 t 0 0 ht)
  rw [fSide_iff]
  cases tr
  · exact fLineA _ _ ht hx
  · exact fLineB _ _ ht hx

theorem fFamily (tr : Bool) (t u x y z : F) (ht : t^2+t+1=0)
    (hy : u*x = u*y) (hz : u*x = u*z) : fSide tr (fSample t u x y z) := by
  by_cases hu : u = 0
  · subst u
    exact fPlane _ _ _ _ _ ht
  apply fSlide tr _ _ _ _ _ u hu
  rw [inv_mul_cancel₀ hu,← hy,← hz]
  exact fLine _ _ _ ht

end GraphMatroidZenith
