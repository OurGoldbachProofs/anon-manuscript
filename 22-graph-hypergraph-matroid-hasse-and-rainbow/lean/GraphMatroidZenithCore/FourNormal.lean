import GraphMatroidZenithCore.FourFamily

namespace GraphMatroidZenith
open GraphMatroidApex

variable {F : Type*} [Field F] [CharP F 2]

def fGrid (u x y z a b c d : F) : FBlock F :=
  ![![1,u,0,0], ![x,1,1,1], ![y,1,a,b], ![z,1,c,d]]

theorem fGrid_root (u x y z a b c d : F)
    (hc : fCorner (fGrid u x y z a b c d) ≠ 0)
    (hz : fZeros (fGrid u x y z a b c d)) :
    a^2+a+1=0 ∧ b=a^2 ∧ c=a^2 ∧ d=a ∧ a ≠ 0 := by
  have g := fThree_of _ (show fShort (fGrid u x y z a b c d) from ⟨rfl,rfl⟩) hz
  simp [fGrid, fCorner, fThree] at hc g
  obtain ⟨hb,hc',hd,ha⟩ := g
  have he : d = a := hd.symm.trans ha
  clear hd
  subst d
  have hb' : b = a^2 := hb.symm.trans (pow_two _).symm
  have hc'' : c = a^2 := hc'.symm.trans (pow_two _).symm
  clear hb hc'
  subst b c
  have h₀ : a ≠ 0 := by intro h; simp [h] at hc
  have h₁ : a ≠ 1 := by
    intro h
    subst a
    grind
  refine ⟨?_,rfl,rfl,rfl,h₀⟩
  apply (mul_eq_zero.mp (show (a*(a-1)) * (a^2+a+1) = 0 from by
    linear_combination ha)).resolve_left
  exact mul_ne_zero h₀ (sub_ne_zero.mpr h₁)

theorem fGrid_other (t u x y z : F) (ht : t ≠ 0)
    (hz : fZeros (fSample t u x y z)) :
    u*x = u*y ∧ u*x = u*z := by
  have g := fThree_of _ (fShort_swap (fSample t u x y z) ⟨rfl,rfl⟩)
    (fZeros_coord _ _ hz)
  simp [fThree,fCoord,fSample,fPerm,fRow] at g
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    linear_combination g.2.1
  · apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    linear_combination g.1

theorem fGrid_side (tr : Bool) (u x y z a b c d : F)
    (hc : fCorner (fGrid u x y z a b c d) ≠ 0) :
    fSide tr (fGrid u x y z a b c d) := by
  intro hv hz
  obtain ⟨ht,rfl,rfl,rfl,hn⟩ := fGrid_root _ _ _ _ _ _ _ _ hc hz
  obtain ⟨hy,hw⟩ := fGrid_other _ u x y z hn hz
  exact fFamily tr _ _ _ _ _ ht hy hw hv hz

omit [CharP F 2] in
theorem fCorner_scale (B : FBlock F) (s r : Quad F) :
    fCorner (fScale (fDiag B s) r) = fProd s * fProd r * fCorner B := by
  unfold fCorner fScale fDiag fProd
  ring

def fGauge (B : FBlock F) : Prop :=
  B 0 0 = 1 ∧ B 0 2 = 0 ∧ B 0 3 = 0 ∧ B 1 1 = 1 ∧
    B 1 2 = 1 ∧ B 1 3 = 1 ∧ B 2 1 = 1 ∧ B 3 1 = 1

omit [CharP F 2] in
theorem fGauge_exists (B : FBlock F) (h : fShort B) (g : fThree B)
    (hc : fCorner B ≠ 0) :
    ∃ s r : Quad F, (∀ i,s i ≠ 0) ∧ (∀ i,r i ≠ 0) ∧ fGauge (fScale (fDiag B s) r) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := fCorner_support B g hc
  let s : Quad F := ![1,(B 1 1)⁻¹,(B 1 2)⁻¹,(B 1 3)⁻¹]
  let r : Quad F := ![(B 0 0)⁻¹,1,(s 1*B 2 1)⁻¹,(s 1*B 3 1)⁻¹]
  have hs (i : Fin 4) : s i ≠ 0 := by fin_cases i <;> simp [s,h₁,h₂,h₃]
  have h₆ := mul_ne_zero (hs 1) h₄
  have h₇ := mul_ne_zero (hs 1) h₅
  refine ⟨s,r,hs,?_,?_⟩
  · intro i
    fin_cases i <;> simp [r,h₀,h₄,h₅,hs]
  · unfold fGauge fScale fDiag
    exact ⟨by simp [s,r,h₀],by simp [h.1],by simp [h.2],by simp [s,r,h₁],
      by simp [s,r,h₂],by simp [s,r,h₃],inv_mul_cancel₀ h₆,inv_mul_cancel₀ h₇⟩

omit [CharP F 2] in
theorem fGauge_eq (B : FBlock F) (h : fGauge B) :
    B = fGrid (B 0 1) (B 1 0) (B 2 0) (B 3 0) (B 2 2) (B 2 3) (B 3 2) (B 3 3) := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [fGrid,a,b,c,d,e,f,g,k]

theorem fFirstCorner (tr : Bool) (B : FBlock F) (h : fShort B) (hc : fCorner B ≠ 0) :
    fSide tr B := by
  intro hv hz
  obtain ⟨s,r,hs,hr,hg⟩ := fGauge_exists B h (fThree_of B h hz) hc
  refine fSide_diag tr B s hs (fSide_scale tr _ r hr ?_) hv hz
  rw [fGauge_eq _ hg]
  apply fGrid_side
  rw [← fGauge_eq _ hg, fCorner_scale]
  exact mul_ne_zero (mul_ne_zero (fProd_ne s hs) (fProd_ne r hr)) hc

theorem fShort_side (tr : Bool) (B : FBlock F) (h : fShort B) : fSide tr B := by
  intro hv hz
  by_cases hc : fCorner B = 0
  · have he := fCorner_sum B h hz
    rw [hc, zero_add] at he
    have hn : fCorner (fCoord B (fPerm 6)) ≠ 0 := he ▸ hv
    exact fSide_coord tr B _ (fFirstCorner tr _ (fShort_swap B h) hn) hv hz
  exact fFirstCorner tr B h hc hv hz

end GraphMatroidZenith
