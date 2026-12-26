import Char2Symplectic.ArcColumns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Polynomial Module Spectrum

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For the arbitrary centre the generic tail shift can make the
quadratic coefficient nonzero unless both possible sources vanish. -/
theorem chooseQuadratic (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : K, a+c*b ≠ 0 := by
  by_cases ha : a = 0
  · exact ⟨1,by simpa [ha] using h.resolve_left (not_not.mpr ha)⟩
  exact ⟨0,by simpa using ha⟩

/-- If the only remaining coefficient of the centre drop is the
constant, the scalar tail shift can still avoid zero. -/
theorem chooseConstant (a : K) : ∃ c : K, a + c ≠ 0 :=
  ⟨1-a,by simp⟩

/-- The two cases have different witnesses. A quadratic drop costs
two visits at every omitted site. A constant drop at the centre
leaves the ordinary observer with no budget for a nonconstant factor.
The number of omitted sites is arbitrary and positive. -/
theorem petalObstruction
    (s : Finset I) (a b : I → ℕ) (u : I → K) (p g f rev : I → K[X])
    (units : ∀ i ∈ s, u i ≠ 0 ∧ p i ≠ 0 ∧ g i ≠ 0)
    (cof : ∀ i ∈ s, f i * rev i = C (u i) * p i * g i)
    (degrees : ∀ i ∈ s, (p i).natDegree = 4 ∧
      (f i).natDegree + a i = 4 ∧ (rev i).natDegree + b i = 4)
    (hits : ∀ i ∈ s, 1 ≤ a i ∧ 1 ≤ b i)
    (lead bare : K) (nz : lead ≠ 0)
    (single : (∀ i ∈ s, b i = 1) → lead = bare) (orth : bare = 0)
    (x y : ℕ) (z : I → ℕ) (j : I) (mem : j ∈ s)
    (Q : K[X]) (D : End K V) (w : V)
    (cases : (∀ i ∈ s, (g i).natDegree = 2) ∨
      (2 ≤ x ∧ 2 ≤ y ∧ x+y+(∑ i ∈ s, z i) = 4 ∧
        Q.natDegree = z j ∧ Q ≠ 0 ∧ w ≠ 0 ∧ (aeval D Q) w = 0)) : False := by
  rcases cases with quad|⟨hx,hy,sum,eq,nq,nw,kill⟩
  · refine quarticAnyLength s a b ?_ hits lead bare nz single orth
    intro i hi
    obtain ⟨hu,hp,hg⟩ := units i hi
    obtain ⟨dp,df,dr⟩ := degrees i hi
    exact splitLoss _ _ _ _ _ _ _ _ _ hu hp hg df dr dp (quad i hi) (cof i hi)
  have positive := positiveCost Q nq D w nw kill
  have part : z j ≤ ∑ i ∈ s, z i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem
  omega

/-- A single resolvent cannot give two nonzero constants in opposite
orders. The coefficient of its rank-one update is unchanged by
translation of the tail variable. -/
theorem offDiagonalConstants (a b e q p : K)
    (he : e ≠ 0) (ab : a = b) (low : q = a*p) (high : q = b*(p+e^4)) :
    a = 0 ∧ b = 0 := by
  rw [← ab,mul_add,← low] at high
  have t : a*e^4 = 0 := add_left_cancel (show q + a*e^4 = q + 0 by
    rw [add_zero]; exact high.symm)
  have ha := (mul_eq_zero.mp t).resolve_right (pow_ne_zero 4 he)
  exact ⟨ha,ab ▸ ha⟩

end Char2Symplectic.Network
