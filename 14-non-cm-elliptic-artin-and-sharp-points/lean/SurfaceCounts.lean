import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SurfaceCounts
open Finset Real

theorem expandBox {r : ℕ} (d D H N Y : ℝ) (hd : 0 < d) (hD : 1 ≤ D)
    (h : d*D^2 < H^r) (lo : 6*Y ≤ d*D^2) (rank : d*D^2 ≤ 3*N) :
    d*D < H^r ∧ 2*Y ≤ N ∧ N/2 ≤ N-Y := by
  have e : d*D ≤ d*D^2 := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    nlinarith only [hD]
  exact ⟨e.trans_lt h,by linarith,by linarith⟩

theorem injective {ι : Type} (F : Finset ι) (n : ι → ℕ) (i : ι → ℝ)
    (B d D : ℝ) (size : d*D^2 < B)
    (per : ∀ x ∈ F, (n x : ℝ) ≤ i x)
    (bezout : ∑ x ∈ F, i x ≤ d*D^2) : ¬ B ≤ ∑ x ∈ F, (n x : ℝ) :=
  not_le.mpr (lt_of_le_of_lt ((sum_le_sum per).trans bezout) size)

theorem smith (N Y Z K : ℝ) (hn : 0 < N) (hy : 2*Y ≤ N)
    (hz : 0 ≤ Z) (h : (N-Y)*Z ≤ N*K) : Z ≤ 2*K := by
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,mul_le_mul_of_nonneg_right hy hz]

theorem growth (D H c b Y r : ℝ) (hp : 0 < Y) (hr : 0 < r)
    (hD : D ≤ c*Y^(1/2 : ℝ)) (hH : H ≤ b*Y^(1/r)) (hh : 0 ≤ H)
    (hc : 0 ≤ c) :
    D*H^2 ≤ (c*b^2)*Y^(1/2+2/r : ℝ) := by
  have t : H^2 ≤ (b*Y^(1/r))^2 := by gcongr
  calc
    _ ≤ c*Y^(1/2 : ℝ)*(b*Y^(1/r))^2 :=
      mul_le_mul hD t (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, Real.rpow_add hp]
      push_cast
      rw [show 1/r*2=2/r by field_simp]
      ring

theorem jetSum (k : ℕ) : 2*(∑ i ∈ range k, (i+1)) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; ring

theorem integrated (t v : ℝ) (ht : 0 < t) :
    v/t - v/(t+1) = v/(t*(t+1)) := by
  field_simp
  ring

theorem frequency (q : ℝ) (hq : 0 < q) :
    q^4/q*q^2=q^5 ∧ q^8*(q^3)⁻¹*q=q^6 ∧ q^12*(q^6)⁻¹=q^6 := by
  constructor
  · field_simp
  constructor <;> field_simp

theorem frames (q : ℝ) :
    (q^4-1)*(q^4-q)*(q^4-q^2)=q^12 - q^10 - q^9 - q^8 + q^7 + q^6 + q^5 - q^3 ∧
    (q^4-1)*(q-1)*q^3=q^8-q^7-q^4+q^3 := by constructor <;> ring

theorem principal (q : ℝ) (hq : 3 < q) :
    (q+1+q^2-1)/(q*(q^2-1)) = 1/(q-1) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q^2-1 := by nlinarith
  field_simp
  ring

theorem inversion (q : ℝ) :
    (q+1)-q=1 ∧ (q^2+q+1)*(1-q)+q^3=1 ∧
    (q^3+q^2+q+1)*(1+q^3)-q*(q^2+1)*(q^2+q+1)-q^6=1 := by
  constructor
  · ring
  constructor <;> ring

-- On the quotient plane, u is the number of fixed nonzero vectors.
theorem noFixed (q u z : ℝ) (hq : 3 < q)
    (h : (u=0 ∧ z=0) ∨ (u=q-1 ∧ z=0) ∨ (u=q^2-1 ∧ z=1)) :
    1-u/(q-1)+q*z = if u=0 then 1 else 0 := by
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q^2-1 := by nlinarith
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp
  · simp [h1.ne']
  · rw [ite_eq_right h2.ne']
    field_simp
    ring

theorem heckeCost (q : ℝ) (hq : 3 < q) :
    (q^4-1)/q*((q-1)/q*q^2*(1+(q^2-1)/(q-1)+q)) ≤ 4*q^6 := by
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q := by linarith
  have hh : 1+(q^2-1)/(q-1)+q=2*q+2 := by field_simp; ring
  rw [hh]
  calc
    _ ≤ q^4/q*(q/q*q^2*(4*q)) := by
      have hs : 0 < q^4-1 := by
        nlinarith only [sq_nonneg (q^2-1),show 1 < q^2 by nlinarith]
      gcongr <;> linarith
    _ = _ := by field_simp

theorem thresholds (s : ℝ) (hs : 7 ≤ s) :
    (1/2:ℝ)+7/28=3/4 ∧ 1-7/28=(3:ℝ)/4 ∧
    (1/2:ℝ)+4/16=3/4 ∧ (3:ℝ)/4<23/30 ∧ 1-s/30 ≤ 23/30 := by
  norm_num
  linarith

theorem crossing (a q : ℝ) (h : q ≤ a) (small : 7*a+q ≤ 7) :
    4*(a+q) ≤ 7 := by linarith

theorem mixed (a q : ℝ) (h : q ≤ a) (small : a ≤ 1) :
    4*a+3*q ≤ 7 := by linarith

theorem higher (a q : ℝ) (h : 0 ≤ a) (small : a+q ≤ 1) :
    4*a+6*q ≤ 7 ∧ 4*a+7*q ≤ 7 := by
  -- a is the logarithmic size of the earlier prime factors.
  constructor <;> linarith

-- Normalised traces on the two test sets for the full complement.
theorem cancel (q : ℝ) (hq : 3 < q) : 1/q^2 - (1/q)/q = 0 := by
  have : 0 < q := by linarith
  field_simp
  ring

-- Conditional average over the nonzero shears after removing the
-- central character. The phase polynomial has at most two roots.
theorem shear (q n : ℝ) (hq : 3 < q) (hn : 0 ≤ n) (hn' : n ≤ 2) :
    |(n*(q-1) - (q-n))/(q*(q-1))| ≤ 2/q := by
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q := by linarith
  rw [abs_div,abs_of_pos (show 0 < q*(q-1) by positivity), div_le_div_iff₀ (by positivity) h2]
  have ha : |n*(q-1)-(q-n)| ≤ 2*(q-1) := by
    rw [abs_le]
    constructor <;> nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right ha h2.le]

theorem blockLower (q D : ℝ) (hq : 3 < q)
    (test : 1/q^2 ≤ (4/q^3)*D) : q ≤ 4*D := by
  have : 0 < q := by linarith
  field_simp at test
  linarith

theorem totalLower (q D : ℝ) (hq : 3 < q)
    (test : (q^4-1)*(q-1)*q ≤ 4*D) : q^6 ≤ 16*D := by
  have u : 0 < q := by linarith
  have v : 2 ≤ q^4 := by
    have : 3^4 ≤ q^4 := by gcongr
    linarith
  have t : q^4*q*q ≤ (2*(q^4-1))*(2*(q-1))*q := by
    have : 0 ≤ q^4-1 := by linarith
    gcongr <;> linarith
  linarith only [t,test]

end SurfaceCounts

#print axioms SurfaceCounts.expandBox
#print axioms SurfaceCounts.injective
#print axioms SurfaceCounts.smith
#print axioms SurfaceCounts.growth
#print axioms SurfaceCounts.jetSum
#print axioms SurfaceCounts.integrated
#print axioms SurfaceCounts.frequency
#print axioms SurfaceCounts.frames
#print axioms SurfaceCounts.principal
#print axioms SurfaceCounts.inversion
#print axioms SurfaceCounts.noFixed
#print axioms SurfaceCounts.heckeCost
#print axioms SurfaceCounts.thresholds
#print axioms SurfaceCounts.crossing
#print axioms SurfaceCounts.mixed
#print axioms SurfaceCounts.higher
#print axioms SurfaceCounts.cancel
#print axioms SurfaceCounts.shear
#print axioms SurfaceCounts.blockLower
#print axioms SurfaceCounts.totalLower
