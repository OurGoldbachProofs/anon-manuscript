import TwistCompatibility.Genus2.DyadicH.OddData

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.OddDisk
open Elliptic.DyadicPadic
open PadicGeneral (centered Separated)
local notation "R" => ZMod 8
variable {h d : ℚ_[2]}

theorem torsion_factors (s : Separated h) (d : ℚ_[2]) (i : Fin 4) :
    Factors (centered h) d (centered h i.castSucc)
      (torsion (cl2 d) (cl2 (h-1)) (cl2 (1+h)) (cl2 h) i) := by
  constructor
  · fin_cases i <;> simp [Fin.sum_univ_succ,torsion] <;> ext <;> simp <;> grind
  have hm := sub_ne_zero.mpr s.right
  have hp : 1+h ≠ 0 := by
    rw [add_comm,← sub_neg_eq_add]
    exact sub_ne_zero.mpr s.left
  have ha : cl2 (-h+1) = negClass + cl2 (h-1) := by
    rw [show -h+1 = -(h-1) by ring,cl_neg hm]
    rfl
  have hb : cl2 (-h-1) = negClass + cl2 (1+h) := by
    rw [show -h-1 = -(1+h) by ring,cl_neg hp]
    rfl
  have hc : cl2 (-h-h) = negClass + (twoClass + cl2 h) := by
    rw [show -h-h = -(2*h) by ring,cl_neg (mul_ne_zero two_ne s.nz),cl_mul two_ne s.nz,cl_two]
    rfl
  have he : cl2 (-1-1) = negClass+twoClass := by
    rw [show (-1-1 : ℚ_[2]) = -2 by ring,cl_neg two_ne,cl_two]
    rfl
  have hf : cl2 (-1-h) = negClass + cl2 (1+h) := by
    rw [show -1-h = -(1+h) by ring,cl_neg hp]
    rfl
  have hg : cl2 (1-h) = negClass + cl2 (h-1) := by
    rw [← neg_sub h 1,cl_neg hm]
    rfl
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [centered,torsion,ha,hb,hc,he,hf,hg,cl_neg s.nz,cl_square one_ne_zero IsSquare.one,
      mn,negClass,add_assoc,one_add_one_eq_two,cl_two,show -1+h = h-1 by ring]

def distantX (D : Cl2) : ℚ_[2] := oddPart D / (denominator D : ℚ_[2])

theorem far_value (a : ℤ_[2]) (d : ℚ_[2]) :
    farDigit (cl2 d) (red a) = cl2 d + cl2 (distantX (cl2 d) - (a : ℚ_[2])) := by
  let D := cl2 d
  obtain ⟨hn,hc⟩ := den_class D
  let u : ℤ_[2] := oddPart D - denominator D * a
  have hu : red u = oddPart D - denominator D * red a := by
    unfold u
    rw [map_sub,map_mul,map_natCast,map_natCast]
  have ho : (red u).val%2 = 1 := by
    rw [hu]
    exact (by decide +kernel : ∀ (D : Cl2) (b : R),
      (oddPart D - denominator D * b).val%2 = 1) _ _
  have hn' : (u : ℚ_[2]) ≠ 0 := Elliptic.Odd.nonzero_norm (Elliptic.Odd.unit_norm (red_odd ho))
  have he : distantX D - (a : ℚ_[2]) = u / (denominator D : ℚ_[2]) := by
    unfold distantX u
    push_cast
    field_simp
  change farDigit D (red a) = D + cl2 (distantX D - (a : ℚ_[2]))
  rw [he,cl_div hn' hn,cl_unit ho,hc,hu]
  simp [farDigit]

theorem distant_factors (hv : FourDivides (h-1)) (d : ℚ_[2]) :
    Factors (centered h) d (distantX (cl2 d)) (distant (cl2 d)) := by
  obtain ⟨u,hu⟩ := hv
  rw [show h = 1+4*(u : ℚ_[2]) by linear_combination hu]
  constructor
  · rw [← trace_eq]
    exact (by decide +kernel : ∀ D : Cl2, trace (distant D) = 0) _
  have HE : ∀ (D : Cl2) (b : R), farDigit D (1+4*b) = farDigit D 1 ∧
      farDigit D (-(1+4*b)) = farDigit D (-1) := by decide +kernel
  have H (a : ℤ_[2]) := far_value a d
  have h₀ := H (-(1+4*u))
  have h₁ := H (-1)
  have h₂ := H 0
  have h₃ := H 1
  have h₄ := H (1+4*u)
  rw [map_neg,map_add,map_one,map_mul,map_ofNat,(HE _ _).2] at h₀
  rw [map_add,map_one,map_mul,map_ofNat,(HE _ _).1] at h₄
  rw [map_neg,map_one] at h₁
  rw [map_zero] at h₂
  rw [map_one] at h₃
  push_cast at h₀ h₁ h₂ h₃ h₄
  intro i _
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  exact h₄

end TwistCompatibility.Genus2.DyadicH.OddDisk
