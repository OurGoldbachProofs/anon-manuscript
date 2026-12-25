import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SpectralWindows

/-- Combine a uniform local bound on one frequency mass with total mass on the other. -/
theorem localMass {ι : Type} (I : Finset ι) (f g : ι → ℝ) (F G : ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hg : ∀ i ∈ I, g i ≤ G)
    (sum : ∑ i ∈ I, f i ≤ F) (hG : 0 ≤ G) :
    ∑ i ∈ I, f i * g i ≤ F * G := by
  calc
    _ ≤ ∑ i ∈ I, f i * G := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hg i hi) (hf i hi)
    _ ≤ F * G := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right sum hG

theorem translateExponent (k r l : ℚ) :
    k+2*r+l-(2+3*r/2) = k+l-2+r/2 := by ring

theorem fullAverages (r : ℚ) (hr : 0 < r) :
    2+3*r/2 < 1+2*r+1 := by linarith

theorem movement (h r : ℝ) (hh : 0 ≤ h) (hb : h ≤ 1) (hr : 0 ≤ r) :
    h^2*r ≤ h*r := by
  exact mul_le_mul_of_nonneg_right (by nlinarith) hr

theorem saturation (b r : ℚ) (h : 3/5 < r) (h' : r < b) :
    3/5 < (r+b)/2 ∧ (r+b)/2 < b := by constructor <;> linarith

/-- A one-sided cutoff preserves the full exponential decay of one factor. -/
theorem oneSided (p q n : ℕ) :
    p^n+q^n ≤ (p+q)^n ∨ n=0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ p (n+1),pow_succ q (n+1),pow_succ (p+q) (n+1)]
      nlinarith only [Nat.mul_le_mul_right (p+q) ih,
        Nat.zero_le (p^(n+1)*q),Nat.zero_le (q^(n+1)*p)]

theorem exceptionalTail (Z F R t : ℝ) (ht : 0 < t)
    (h : Z*t^2 ≤ F*R) (hR : R ≤ t^2) (hF : 0 ≤ F) : Z ≤ F := by
  exact (mul_le_mul_iff_left₀ (pow_pos ht 2)).mp
    (h.trans (mul_le_mul_of_nonneg_left hR hF))

theorem spectralBudget (α θ : ℚ) (h : (1-θ)/2 ≤ α) :
    1-θ-2*α ≤ 0 := by linarith

theorem powerScale (m u θ : ℚ) (h : (4*m-1)*u+θ=1) :
    (u-θ)/2 - 2*m*u = -1/2 := by linarith

theorem firstTwo :
    (3/5+(4/35)/2:ℚ)+3*(4/35)=1 ∧
    (3/5+(4/75)/2:ℚ)+7*(4/75)=1 ∧
    (1-5/8:ℚ)/2=3/16 := by norm_num

theorem sharpOscillation (v u θ ρ : ℚ)
    (mono : θ ≤ ρ ∨ θ-ρ ≤ (v-u)/2)
    (order : v ≤ u → θ ≤ ρ) :
    u-ρ-2*max u v ≤ -v-θ := by
  rcases le_total v u with hv | hv
  · rw [max_eq_left hv]
    linarith only [order hv,hv]
  · rw [max_eq_right hv]
    rcases mono with h | h
    · linarith
    · linarith

/-- A translated family of arcs can be bounded using the mass on just one leg. -/
theorem translatedMass {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a b : ι → ℝ) (w : κ → ℝ) (shift : κ → ι → ι) (B A R : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i, b i ≤ B) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (total : ∑ i ∈ I, a i ≤ A)
    (kernel : ∑ j ∈ J, w j ≤ R) :
    ∑ j ∈ J, w j * (∑ i ∈ I, a i * b (shift j i)) ≤ R * (A*B) := by
  calc
    _ ≤ ∑ j ∈ J, w j * (A*B) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj)
      exact localMass I a (fun i => b (shift j i)) A B ha (fun i _ => hb _) total hB
    _ ≤ R * (A*B) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right kernel (mul_nonneg hA hB)

/-- Two log powers in the grid and one in the total mass give the sixth-power test. -/
theorem logWindow (L R e : ℝ) (hr : 0 < R) (he : 0 ≤ e)
    (size : L^6 ≤ e^2 * R) :
    L^3 / Real.sqrt R ≤ e := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hr)]
  apply le_of_sq_le_sq _ (mul_nonneg he (Real.sqrt_nonneg R))
  rw [mul_pow, Real.sq_sqrt hr.le, ← pow_mul]
  exact size

/-- The cost of the discarded columns in a finite orthonormal expansion. -/
theorem weightedTail {ι κ : Type} (I : Finset ι) (J : Finset κ) (U : ι → κ → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (t : ℝ) (ha : ∀ i ∈ I, |a i| ≤ 1)
    (hb : ∀ j ∈ J, |b j| ≤ t) :
    (∑ i ∈ I, ∑ j ∈ J, (a i * U i j * b j)^2) ≤
      t^2 * ∑ i ∈ I, ∑ j ∈ J, (U i j)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := mul_le_mul (ha i hi) (hb j hj) (abs_nonneg _) zero_le_one
  rw [one_mul,← abs_mul] at h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  calc
    _ = (a i * b j)^2 * (U i j)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (sq_nonneg _)

/-- In a reversed diagonal every entry survives the same cutoff. -/
theorem reversedDiagonal (c : ℝ) (hc : 0 ≤ c) (i j p : ℕ) (hp : p ≠ 0) :
    Real.exp (-c * ((i+j : ℕ) : ℝ)^p) ≤
      Real.exp (-c * (i : ℝ)^p) * Real.exp (-c * (j : ℝ)^p) := by
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc)
  exact_mod_cast (oneSided i j p).resolve_right hp

/-- Matching exponents for the endpoint-adapted mesh. -/
theorem weightedMesh (m u v g t : ℚ) (hm : 1 ≤ m)
    (mesh : (2*m-1)*u + g*t ≤ (2*m-1)*v) :
    -(4*m-2)*v + 2*g*t ≤ -(4*m-2)*u ∧ 0 < 2*m-1 := by
  constructor <;> linarith

end SpectralWindows

#print axioms SpectralWindows.localMass
#print axioms SpectralWindows.translateExponent
#print axioms SpectralWindows.fullAverages
#print axioms SpectralWindows.movement
#print axioms SpectralWindows.saturation
#print axioms SpectralWindows.oneSided
#print axioms SpectralWindows.exceptionalTail
#print axioms SpectralWindows.spectralBudget
#print axioms SpectralWindows.powerScale
#print axioms SpectralWindows.firstTwo
#print axioms SpectralWindows.sharpOscillation
#print axioms SpectralWindows.translatedMass
#print axioms SpectralWindows.logWindow
#print axioms SpectralWindows.weightedTail
#print axioms SpectralWindows.reversedDiagonal
#print axioms SpectralWindows.weightedMesh
