import SerreUniformitySiegelAndNonSplitCartan.SusMShifts
import SerreUniformitySiegelAndNonSplitCartan.SusMWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix
open scoped MatrixGroups commutatorElement

variable {H : Subgroup IntegralGroup} {P : ℕ} {p : Nat.Primes} {e : Nat.Primes → ℕ}

theorem specialRoot (hp : 5 ≤ P)
    (full : ∀ q : Nat.Primes, P < q.val → FullSpecial (H.map (residual q)))
    (closed : CongruenceClosed H) (he : 0 < e p) (z : PadicInt p.val)
    (f : PadicInt p.val → LocalGroup p)
    (powers : ∀ t : PadicInt p.val, ∀ n : ℕ, (f t)^n = f (↑n * t))
    (source : ∀ t : PadicInt p.val, let r := (p.val : PadicInt p.val) ^ e p
      ∃ g : slice H, g.val p = f (4*r^2*(1+r)*t)) (hs : p ∈ lowPrimes P) :
    Pi.mulSingle p (f ((p.val : PadicInt p.val) ^ rootDepth (lowPrimes P) e p * z)) ∈ H := by
  apply closed
  intro T k hk
  let S := lowPrimes P
  let b := otherPowers S p k
  let n := residualCost S * b
  obtain ⟨t,ht⟩ := clearUnits S p e he b (otherCoprime ..) z
  obtain ⟨g,hg⟩ := source t
  let a := g.val ^ n
  have da : determinant a = 1 := by
    have h : determinant g.val = 1 := g.property.2
    exact (map_pow _ _ _).trans (by rw [h,one_pow])
  let u : IntegralGroup := fun q => if q ∈ S then 1 else (a q)⁻¹
  have hu : u ∈ H := by
    apply tailInclusion H hp full closed
    · funext q
      change GeneralLinearGroup.det (u q) = 1
      have j : GeneralLinearGroup.det (a q) = 1 := congrFun da q
      by_cases h : q ∈ S <;> simp [u,h,j]
    · intro q hq
      exact ite_eq_left hq
  refine ⟨a * u,H.mul_mem (H.pow_mem g.property.1 _) hu,?_⟩
  intro q _
  by_cases hqp : q = p
  · subst q
    have ha : a p = f ((p.val : PadicInt p.val) ^ rootDepth (lowPrimes P) e p * z) := by
      change (g.val p)^n = _
      rw [hg, powers, ht]
    unfold reduction
    simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mul_apply,
      Pi.mulSingle_eq_same, show u p = 1 from ite_eq_left hs, mul_one, ha]
  · have huq : (Pi.mulSingle p (f ((p.val : PadicInt p.val) ^ rootDepth (lowPrimes P) e p * z)) :
        IntegralGroup) q = 1 := Pi.mulSingle_eq_of_ne hqp _
    by_cases hq : q ∈ S
    · have j := annihilateOther hq hqp (hk q) g
      change reduction q (k q) a = 1 at j
      change GeneralLinearGroup.map (PadicInt.toZModPow (k q)) (a q) = 1 at j
      unfold reduction
      simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mul_apply, huq,
        show u q = 1 from ite_eq_left hq, mul_one, j, map_one]
    · unfold reduction
      simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mul_apply, huq,
        show u q = (a q)⁻¹ from ite_eq_right hq, mul_inv_cancel]

theorem rootGenerated {p : Nat.Primes} {e : ℕ} (he : 0 < e)
    (H : Subgroup IntegralGroup)
    (up : ∀ t : PadicInt p.val, Pi.mulSingle p (upperStep ((p.val : PadicInt p.val)^e*t)) ∈ H)
    (lo : ∀ t : PadicInt p.val, Pi.mulSingle p (lowerStep ((p.val : PadicInt p.val)^e*t)) ∈ H)
    (g : LocalGroup p) (hg : GeneralLinearGroup.det g = 1)
    (hr : GeneralLinearGroup.map (PadicInt.toZModPow (2 * e)) g = 1) :
    Pi.mulSingle p g ∈ H := by
  have hred := (GeneralLinearGroup.ext_iff _ _).mp hr
  have h01 := hred 0 1
  have h10 := hred 1 0
  have h11 := hred 1 1
  simp only [GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply, zero_ne_one,
    one_ne_zero, ↓reduceIte] at h01 h10 h11
  obtain ⟨x, hx⟩ := offDiagonalAtDouble h01
  obtain ⟨y, hy⟩ := offDiagonalAtDouble h10
  obtain ⟨z, hz⟩ := diagonalAtDouble h11
  let r := (p.val : PadicInt p.val) ^ e
  have hd : IsUnit (1 + r ^ 2 * z) := by
    rw [sq, mul_assoc]
    exact onePlusLevelUnit he (r * z)
  obtain ⟨a, b, hab⟩ := pivotFactor hg r x y z hx hy hz hd
  have uu : Pi.mulSingle p (upperStep r) ∈ H := by simpa [r] using up 1
  rw [hab, sq, mul_assoc r r a, mul_assoc r r b, commutatorElement_def,
    upperInv,lowerInv, ← mul_neg, Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_mul,
    Pi.mulSingle_mul, Pi.mulSingle_mul]
  have ui : Pi.mulSingle p (upperStep (-r)) ∈ H := by simpa [r] using up (-1)
  exact H.mul_mem (H.mul_mem (up _) (H.mul_mem (H.mul_mem (H.mul_mem uu (lo _)) ui)
    (lo _))) (lo _)

end SerreUniformitySiegelAndNonSplitCartan
