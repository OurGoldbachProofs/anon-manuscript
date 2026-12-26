import TwistCompatibility.Genus2.DyadicH.Inversion

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open PadicGeneral (Separated centered)
local notation "𝔽" => ZMod 2
variable {h d : ℚ_[2]}

def twoClass : Cl2 := (1,0,0)

theorem cl_two : cl2 2 = twoClass := by
  have h : Elliptic.Odd.angular (2 : ℚ_[2]) = 1 := by
    apply Subtype.ext
    change (2 : ℚ_[2])/2^(2 : ℚ_[2]).valuation = 1
    rw [show (2:ℚ_[2]).valuation = 1 from Padic.valuation_p,zpow_one,div_self two_ne]
  rw [cl2,h,map_one,show (2:ℚ_[2]).valuation = 1 from Padic.valuation_p]
  rfl

def FourDivides (h : ℚ_[2]) := ∃ u : ℤ_[2], h = 4*(u : ℚ_[2])

theorem offsets (hv : FourDivides h) :
    cl2 (1-h) = cl2 (1+h) ∧ (cl2 (1+h) = 0 ∨ cl2 (1+h) = (0,0,1)) := by
  obtain ⟨u,rfl⟩ := hv
  have he : ∀ a : ZMod 8, (1-4*a).val%2 = 1 ∧ (1+4*a).val%2 = 1 ∧
      bits (1-4*a) = bits (1+4*a) ∧ (bits (1+4*a) = 0 ∨ bits (1+4*a) = (0,1)) := by
    decide +kernel
  obtain ⟨hl,hr,he',ht⟩ := he (red u)
  have h₁ := cl_unit (a := 1-4*u) (by rw [map_sub,map_one,map_mul,map_ofNat]; exact hl)
  have h₂ := cl_unit (a := 1+4*u) (by rw [map_add,map_one,map_mul,map_ofNat]; exact hr)
  rw [map_sub,map_one,map_mul,map_ofNat,he'] at h₁
  rw [map_add,map_one,map_mul,map_ofNat] at h₂
  push_cast at h₁ h₂
  change cl2 (1 - 4*(u : ℚ_[2])) = _ at h₁
  change cl2 (1 + 4*(u : ℚ_[2])) = _ at h₂
  rw [h₁,h₂]
  exact ⟨rfl,ht.imp (fun h => by rw [h]; rfl) (fun h => by rw [h])⟩

def minusRow (D A : Cl2) : Five :=
  ![D+negClass+A,twoClass,D+negClass,D+negClass+twoClass,D+negClass+A]

def plusRow (D A : Cl2) : Five :=
  ![D+A,D+twoClass,D,twoClass,D+A]

theorem minus_factors (s : Separated h) (hv : FourDivides h) (d : ℚ_[2]) :
    Factors (centered h) d (-1) (minusRow (cl2 d) (cl2 (1+h))) := by
  constructor
  · simp [Fin.sum_univ_succ,minusRow]
    ext <;> simp <;> grind
  have hm : 1-h ≠ 0 := sub_ne_zero.mpr s.right.symm
  have hp : 1+h ≠ 0 := by
    rw [add_comm,← sub_neg_eq_add]
    exact sub_ne_zero.mpr s.left
  have ha := (offsets hv).1
  have he : cl2 (-1+h) = negClass + cl2 (1+h) := by
    rw [show -1+h = -(1-h) by ring,cl_neg hm,ha]
    rfl
  have hf : cl2 (-1-h) = negClass + cl2 (1+h) := by
    rw [show -1-h = -(1+h) by ring,cl_neg hp]
    rfl
  have hg : cl2 (-1-1) = negClass + twoClass := by
    rw [show (-1-1 : ℚ_[2]) = -2 by ring,cl_neg two_ne,cl_two]
    rfl
  intro i
  fin_cases i <;> simp [centered,minusRow,he,hf,hg,mn,add_assoc,negClass]

theorem plus_factors (hv : FourDivides h) (d : ℚ_[2]) :
    Factors (centered h) d 1 (plusRow (cl2 d) (cl2 (1+h))) := by
  constructor
  · simp [Fin.sum_univ_succ,plusRow]
    ext <;> simp <;> grind
  intro i
  have ht : cl2 (1+1) = twoClass := by rw [one_add_one_eq_two,cl_two]
  fin_cases i <;> simp [centered,plusRow,(offsets hv).1,ht,cl_square one_ne_zero IsSquare.one]

/-- The numerator and denominator for an ordinary point beyond the integral disk. -/
def numerator (D : Cl2) : ℕ :=
  (if D.1 = 0 then 1 else 5) * (1+2*D.2.1.val+4*D.2.2.val)

def denominator (D : Cl2) : ℕ := if D.1 = 0 then 4 else 2

def entry (D : Cl2) (a : ZMod 8) : Cl2 :=
  D + (D.1,bits (numerator D - denominator D*a))

def outer (D : Cl2) : Five := ![entry D 0,entry D (-1),entry D 0,entry D 1,entry D 0]

def far (D : Cl2) : ℚ_[2] := numerator D / (denominator D : ℚ_[2])

theorem den_class (D : Cl2) :
    (denominator D : ℚ_[2]) ≠ 0 ∧ cl2 (denominator D : ℚ_[2]) = (D.1,0,0) := by
  rcases (by decide : ∀ c : 𝔽, c = 0 ∨ c = 1) D.1 with h|h
  · have hf : (4:ℚ_[2]) ≠ 0 := by norm_num
    have hs := cl_square hf ⟨2,by norm_num⟩
    simp only [denominator,h,↓reduceIte,Nat.cast_ofNat]
    exact ⟨hf,hs⟩
  simp only [denominator,h,one_ne_zero,↓reduceIte,Nat.cast_ofNat]
  exact ⟨two_ne,cl_two⟩

theorem entry_value (a : ℤ_[2]) (d : ℚ_[2]) :
    entry (cl2 d) (red a) = cl2 d + cl2 (far (cl2 d) - (a : ℚ_[2])) := by
  let D := cl2 d
  obtain ⟨hn,hc⟩ := den_class D
  let u : ℤ_[2] := numerator D - denominator D * a
  have hu : red u = numerator D - denominator D * red a := by
    unfold u; rw [map_sub,map_mul,map_natCast,map_natCast]
  have ho : (red u).val%2 = 1 := by
    rw [hu]
    exact (by decide +kernel : ∀ (D : Cl2) (b : ZMod 8),
      (numerator D - denominator D * b).val%2 = 1) _ _
  have hn' : (u : ℚ_[2]) ≠ 0 := Elliptic.Odd.nonzero_norm (Elliptic.Odd.unit_norm (red_odd ho))
  have he : far D - (a : ℚ_[2]) = u / (denominator D : ℚ_[2]) := by
    unfold far u
    push_cast
    field_simp
  change entry D (red a) = D + cl2 (far D - (a : ℚ_[2]))
  rw [he,cl_div hn' hn,cl_unit ho,hc,hu]
  simp [entry]

theorem outer_factors (hv : FourDivides h) (d : ℚ_[2]) :
    Factors (centered h) d (far (cl2 d)) (outer (cl2 d)) := by
  obtain ⟨u,rfl⟩ := hv
  constructor
  · have hz (D : Cl2) : ∑ i, outer D i = 0 := by
      simp [Fin.sum_univ_succ,outer]
      revert D
      decide +kernel
    exact hz _
  have HE : ∀ (D : Cl2) (b : ZMod 8), entry D (4*b) = entry D 0 ∧
      entry D (-(4*b)) = entry D 0 := by decide +kernel
  have H (a : ℤ_[2]) := entry_value a d
  have h₀ := H (-(4*u))
  have h₁ := H (-1)
  have h₂ := H 0
  have h₃ := H 1
  have h₄ := H (4*u)
  rw [map_neg,map_mul,map_ofNat,(HE _ _).2] at h₀
  rw [map_mul,map_ofNat,(HE _ _).1] at h₄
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

end TwistCompatibility.Genus2.DyadicH
