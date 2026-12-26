import FixedResidueHughes.AverageLemmas

namespace FixedResidueHughes

/-- Write y^2=A/(v+c).  A variation of the coefficient of v in the
Fourier phase has derivative v, including on the critical locus. -/
theorem reciprocalVariation {K : Type} [Field K] (y z a b t : K)
    (hy : y ≠ 0) (hz : z ≠ 0) (h : 2*y*z*a+y^2*b=0) (ht : t*z=y) :
    2*a+t*b=0 := by
  apply (mul_eq_zero.mp (show y*z*(2*a+t*b)=0 by
    linear_combination h+y*b*ht)).resolve_left (mul_ne_zero hy hz)

theorem movingPhase {K : Type} [Field K] (a b t v : K)
    (hc : 2*a+t*b=0) : 2*a+t*b+v=v := by rw [hc,zero_add]

theorem secondLength (δ u ρ z g f L : ℚ) :
    let M := 1/2+δ-z+2*ρ-2*g
    let T := M-(1/2+3*δ+u-f)
    let R := M-L
    R-T=1/2+3*δ+u-f-L := by dsimp only; ring

theorem postCharge (s f z g w R T K : ℚ) (hw : 3*w ≤ f) (hf : 3*z ≤ f)
    (hk : 4 ≤ K) :
    K*(s-f+2*w-g)+(R-z-2*g)/2-(T+f-z-2*g)
      ≤ K*s+R/2-T-(K/3+5/6)*f-(K-1)*g := by
  nlinarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ K by linarith),hf]

theorem secondProjection (R V s a b : ℚ)
    (ha : a+2*s < V) (hb : b+4*s < V)
    (hc : 4*s+(R-a-b)/2 < V) (hd : 8*s < R-a-b) :
    14*s+R < 4*V ∧ 8*s < V := by constructor <;> linarith

theorem doubleProjection (δ ρ S L : ℚ)
    (hr : 4*δ < ρ) (hs : 3*δ/2+ρ-1/4 < S)
    (ha : L+6*S < 2*(2*ρ-2*δ))
    (hb : let R := 1/2+δ+2*ρ-L
          let T := 2*ρ-2*δ
          14*(4*S+R/2-T)+R < 4*(R-T)) : δ < 9/184 := by
  dsimp only at hb
  linarith

theorem fourProjection (δ ρ S L : ℚ)
    (hr : 4*δ+1/10 < ρ) (hs : 3*δ/2+1/10+ρ-1/4 < S)
    (ha : L+30*S < 4*(2*ρ-2*δ-1/10))
    (hb : let R := 1/2+δ+2*ρ-L
          let T := 2*ρ-2*δ-1/10
          14*(16*S+R/2-T)+R < 4*(R-T)) : δ < 17/1772 := by
  dsimp only at hb
  linarith

theorem boundsAtTargets :
    7/144 < (489:ℚ)/10000 ∧ 3/314 < (959:ℚ)/100000 ∧
    (9:ℚ)/184 < 1/20 ∧ (17:ℚ)/1772 < 1/100 ∧
    (2754:ℚ)/1000000 < 1/100 ∧ (18959:ℚ)/1000000 < 1/50 := by norm_num

end FixedResidueHughes
