import FixedResidueHughes.Kloosterman

namespace FixedResidueHughes

section
variable {R : Type} [CommRing R]

theorem frequencyCollapse (a h k u v : R) :
    a*h*v - a*k*u = a*(h*v-k*u) := by ring

/-- A primitive relation gives an honest one-parameter lattice, even when
neither coefficient stays invertible at every prime of the final modulus. -/
theorem primitiveLine (a b F G h p q t x y : R)
    (c : p*a+q*b=1) (d : a*G-b*F=h) :
    a*y-b*x=h*t ↔ ∃! z, x=a*z+F*t ∧ y=b*z+G*t := by
  constructor
  · intro r
    refine ⟨p*(x-F*t)+q*(y-G*t), ⟨?_,?_⟩,?_⟩
    · linear_combination -(x-F*t)*c - q*r + q*t*d
    · linear_combination -(y-G*t)*c + p*r - p*t*d
    · rintro z ⟨hx,hy⟩
      rw [hx, hy]
      linear_combination -z*c
  · rintro ⟨z,⟨hx,hy⟩,_⟩
    rw [hx,hy]
    linear_combination t*d

theorem determinantShift (a b F G w B z t h l : R)
    (d : a*G-b*F=h) :
    let X := a*z+(F+B*w)*t
    let Y := b*z+(G+B*w)*t
    let H := h+B*w*(a-b)
    a*(G+B*w)-b*(F+B*w)=H ∧
    w*l*a*Y-w*l*b*X = (w*t)*(l*H) ∧
    a*Y-b*X=H*t := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination d
  · linear_combination w*l*t*d
  · linear_combination t*d

theorem adjugateFormula (a b c d x y : R) :
    d*(a*x+c*y)-c*(b*x+d*y)=(a*d-b*c)*x ∧
    a*(b*x+d*y)-b*(a*x+c*y)=(a*d-b*c)*y := by
  constructor <;> ring

theorem latticeInverse (a b c d : R) (h : IsUnit (a*d-b*c)) :
    Function.Bijective (fun p : R × R => (a*p.1+c*p.2,b*p.1+d*p.2)) := by
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp h
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    rcases e with ⟨e,f⟩
    constructor
    · linear_combination s*d*e - s*c*f - (x-u)*hs
    · linear_combination s*a*f - s*b*e - (y-v)*hs
  · rintro ⟨x,y⟩
    refine ⟨(s*(d*x-c*y),s*(a*y-b*x)),?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · linear_combination x*hs
    · linear_combination y*hs

end

section
variable {K : Type} [Field K]

theorem determinantPhase (x y t u v a : K) (hx : x ≠ 0)
    (hy : y ≠ 0) (ht : t ≠ 0) (h : u*y-v*x=t*a) :
    u/(t*x)-v/(t*y)=a/(x*y) := by
  field_simp
  linear_combination h

theorem changeToTriple (u v a x y : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (u*x)*(v*y)*(a/(x*y))=a*u*v ∧ (u*x)/u=x ∧ (v*y)/v=y := by
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem omittedLine [DecidableEq K] (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    Function.Injective (fun p : {p : K × K // a*p.2=b*p.1} =>
      if a = 0 then p.val.2 else p.val.1) := by
  rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨u,v⟩,hu⟩ e
  change a*y=b*x at hx
  change a*v=b*u at hu
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
    simp only [ha, ite_true] at e
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hb
      (hx.symm.trans ((congrArg (a * ·) e).trans hu))) e)
  · simp only [ite_eq_right ha] at e
    exact Subtype.ext (Prod.ext e (mul_left_cancel₀ ha
      (hx.trans ((congrArg (b * ·) e).trans hu.symm))))

end

/-- One exceptional multiple per divisor is bounded by volume. -/
theorem oneExceptional (m f l K Z J v : ℚ)
    (hK : 0 ≤ K) (hv : 0 < v) :
    (K/v+1)*min (Z*J) (m*f*l*v) ≤ K*m*f*l+Z*J := by
  rw [add_mul, one_mul]
  have h := mul_le_mul_of_nonneg_left (min_le_right (Z*J) (m*f*l*v))
    (div_nonneg hK hv.le)
  apply add_le_add _ (min_le_left _ _)
  convert h using 1
  field_simp

theorem latticeVolume (a n j m l : ℚ)
    (ha : a ≠ 0) (hn : n ≠ 0) (hj : j ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) :
    (a/l)^2 * ((a*n/(l*j))*m*l*(1+n*l/(a*m))*(1+j/m)+n*l/a*j)/n^2 =
      a^3*m/(l^2*j*n)+a^2/(l*j)+a^3/(l^2*n)+a^2/(l*m)+a*j/(l*n) := by
  field_simp
  ring


theorem volumeWithDivisor (a n j m l v : ℚ)
    (ha : a ≠ 0) (hn : n ≠ 0) (hj : j ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) :
    (a/l)^2 * ((a*n/(l*j))*m*v*(1+n*l/(a*m))*(1+j/m)+n*l/a*j)/n^2 =
      a^3*m*v/(l^3*j*n)+a^2*v/(l^2*j)+a^3*v/(l^3*n)+a^2*v/(l^2*m)+a*j/(l*n) := by
  field_simp
  ring

theorem baseSpecialization (δ η b ε v : ℚ)
    (hd : -ε ≤ δ) (hd' : δ ≤ 51/2000+ε)
    (he : 0 < ε) (he' : ε < 1/100000000)
    (hη : 55/1000 ≤ η) (hη' : η ≤ 85/1000)
    (hb : 2*ε ≤ b) (hb' : b ≤ 1/10000+4*ε)
    (hv : 2*δ+b+6*ε ≤ v) (hv' : v ≤ 2*δ+b+6*ε+1/10000) :
    let h := 2*δ+b+ε
    let y := h+v
    δ < η ∧ h+5*ε ≤ v ∧ y ≤ 4*(51/2000)+4/10000 ∧
    0 < y+11/100000-b ∧ y+21/100000 < 1/2-η ∧
    6*y+4*η+2*(3/10000) ≤ 1-9/200 ∧ 10*ε < 1/10000 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem rootBudgets :
    (1/54 - 1/62 : ℚ) = 2/837 ∧ (1/84-1/136 : ℚ) = 13/2856 ∧
    (1/4+1/156 : ℚ) = 10/39 ∧ (1/4+1/248 : ℚ) = 63/248 ∧
    (1/2+7/248 : ℚ) = 131/248 ∧ (131/248 : ℚ) < 4/7 := by norm_num

end FixedResidueHughes
