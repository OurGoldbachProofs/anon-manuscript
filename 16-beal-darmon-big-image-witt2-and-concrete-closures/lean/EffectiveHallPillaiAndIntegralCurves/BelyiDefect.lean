import Mathlib
import EffectiveHallPillaiAndIntegralCurves.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.BelyiDefect

variable {I : Type*} [Fintype I]

theorem totalIndex (f : Interfaces.BelyiData I) : (∑ i, f.index i) = 3*f.degree := by
  calc
    _ = ∑ i, ∑ j : Fin 3, if f.value i = j then f.index i else 0 := by simp
    _ = ∑ j : Fin 3, ∑ i, if f.value i = j then f.index i else 0 := Finset.sum_comm
    _ = _ := by simp_rw [f.fibres]; simp

theorem defects (f : Interfaces.BelyiData I) :
    Fintype.card I + 2*f.genus = f.degree + 2 := by
  have hs : (∑ i, (f.index i - 1)) + Fintype.card I = 3*f.degree := by
    calc
      _ = ∑ i, ((f.index i - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
      _ = _ := by simp_rw [Nat.sub_add_cancel (f.indexPos _)]; exact totalIndex f
  have := f.hurwitz
  omega

theorem sectionRoom (f : Interfaces.BelyiData I) (hg : 2 ≤ f.genus) :
    Fintype.card I + 1 < f.degree ∧
    f.degree * Fintype.card I + f.genus ≤ (Fintype.card I+1)*f.degree := by
  have h := defects f
  have a := f.degreePos
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Fintype.card I)]
  omega

/-- A section with contact order equal to the map degree. The input height
is the height of the image on the line. -/
theorem absorb (f : Interfaces.BelyiData I) (hg : 2 ≤ f.genus)
    {H N C E : ℝ} (hH : 0 ≤ H)
    (three : ((f.degree:ℝ)-1/2)*H ≤ (f.degree:ℝ)*(N+C))
    (zeros : (f.degree:ℝ)*N ≤ ((Fintype.card I:ℝ)+1)*H + E) :
    H ≤ 2*((f.degree:ℝ)*C+E) := by
  have l : (Fintype.card I:ℝ)+2 ≤ f.degree := by
    exact_mod_cast (show Fintype.card I + 2 ≤ f.degree by
      have := (sectionRoom f hg).1
      omega)
  linarith [mul_le_mul_of_nonneg_right l hH]

theorem embedding (f : Interfaces.BelyiData I) (hg : 2 ≤ f.genus)
    {H N C E Y U T : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (three : ((f.degree:ℝ)-1/2)*H ≤ (f.degree:ℝ)*(N+C))
    (zeros : (f.degree:ℝ)*N ≤ ((Fintype.card I:ℝ)+1)*H + E)
    (comparison : Y ≤ U*H + T) :
    Y ≤ 2*U*((f.degree:ℝ)*C+E)+T := by
  linarith [mul_le_mul_of_nonneg_left (absorb f hg hH three zeros) hU]

/-- For the map on the quintic model the multiplicities are five, two and ten. -/
def quinticIndex (i : Fin 8) : ℕ := if i < 2 then 5 else if i < 7 then 2 else 10

def quinticValue (i : Fin 8) : Fin 3 := if i < 2 then 0 else if i < 7 then 1 else 2

def quintic : Interfaces.BelyiData (Fin 8) where
  genus := 2
  degree := 10
  degreePos := by decide
  value := quinticValue
  index := quinticIndex
  indexPos := by intro i; unfold quinticIndex; split_ifs <;> decide
  fibres := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, quinticValue, quinticIndex]
  hurwitz := by norm_num [Fin.sum_univ_succ, quinticIndex]

theorem quinticBound {H N C E : ℝ} (hH : 0 ≤ H) (three : 19*H ≤ 20*(N+C))
    (zeros : 10*N ≤ 9*H+E) : H ≤ 20*C+2*E := by
  have h := absorb quintic (by decide) hH (N := N) (C := C) (E := E)
  simp only [quintic, Fintype.card_fin, Nat.cast_ofNat] at h
  linarith [h (by linarith) (by linarith)]

end EffectiveHallPillaiAndIntegralCurves.BelyiDefect

#print axioms EffectiveHallPillaiAndIntegralCurves.BelyiDefect.totalIndex
#print axioms EffectiveHallPillaiAndIntegralCurves.BelyiDefect.defects
#print axioms EffectiveHallPillaiAndIntegralCurves.BelyiDefect.sectionRoom
#print axioms EffectiveHallPillaiAndIntegralCurves.BelyiDefect.absorb
#print axioms EffectiveHallPillaiAndIntegralCurves.BelyiDefect.embedding
#print axioms EffectiveHallPillaiAndIntegralCurves.BelyiDefect.quinticBound
