import CondensedAnalytic.LiquidTheory.NuclearProduct

/-! A scalar inequality for the sharp row and column grouping
bound at p=q=1/2. The secant estimate reduces to a polynomial. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b x y z t P Q L : ℝ}

def root (x : ℝ) := x ^ ((1:ℝ)/3)
def potential (P : ℝ) := (root P)^2
def K := root (27/16)

lemma root_nn (h : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg h _
lemma root_pos (h : 0 < x) : 0 < root x := Real.rpow_pos_of_pos h _

@[simp] lemma root_zero : root 0 = 0 := Real.zero_rpow (by norm_num)
@[simp] lemma potential_zero : potential 0 = 0 := by simp [potential]

lemma root_cube (h : 0 ≤ x) : (root x)^3 = x := by
  rw [root,show (1:ℝ)/3 = ((3:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow h (by decide)

lemma root_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : root (x*y) = root x * root y :=
  Real.mul_rpow hx hy

lemma root_mono (hx : 0 ≤ x) (h : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow hx h (by norm_num)

lemma potential_nn (x : ℝ) : 0 ≤ potential x := sq_nonneg _

lemma potential_mono (hx : 0 ≤ x) (h : x ≤ y) : potential x ≤ potential y :=
  pow_le_pow_left₀ (root_nn hx) (root_mono hx h) _

lemma potential_cube (hx : 0 ≤ x) : (potential x)^3 = x^2 := by
  rw [potential,← pow_mul,mul_comm 2 3,pow_mul,root_cube hx]

lemma secant (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (P-Q)^4 ≤ (potential P-potential Q)^3 * (27/16 * (P^2-Q^2)) := by
  have hu := root_nn hP
  have hv := root_nn hQ
  set u := root P
  set v := root Q
  have he : 0 ≤ (u-v)^6*(u^2+u*v+v^2)*
      (11*u^4+55*u^3*v+84*u^2*v^2+55*u*v^3+11*v^4) := by positivity
  change _ ≤ (u^2-v^2)^3 * _
  have h₁ : P = u^3 := (root_cube hP).symm
  have h₂ : Q = v^3 := (root_cube hQ).symm
  rw [h₁,h₂]
  linarith only [he]

lemma quartic (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z^4 ≤ x^3*y) : 4*z ≤ 3*x+y := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  have he : 0 ≤ (x-y)^2*(81*x^2+14*x*y+y^2) := by positivity
  linarith only [he,h]

lemma slice (hL : 0 ≤ L) (ha : 0 ≤ a) (hQ : 0 ≤ Q) (he : P = Real.sqrt a + Q) :
    4*L^3*a ≤ 3*L^4*(potential P - potential Q)*(root a)^2 + 27/16*(P^2-Q^2) := by
  have h : Q ≤ P := by rw [he]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hp := hQ.trans h
  let δ := potential P - potential Q
  let D := 27/16*(P^2-Q^2)
  have hd : 0 ≤ δ := sub_nonneg.mpr (potential_mono hQ h)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_left₀ hQ h 2))
  have hs : a^2 ≤ δ^3*D := by
    have e : (P-Q)^2 = a := by rw [he,add_sub_cancel_right,Real.sq_sqrt ha]
    exact (show a^2 = (P-Q)^4 by rw [← e]; ring).trans_le (secant hp hQ)
  have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ L^12*a^2 by positivity)
  have hy : (L^3*a)^4 ≤ (L^4*δ*(root a)^2)^3*D := by
    calc
      _ = L^12*a^2*a^2 := by ring
      _ ≤ _ := hx
      _ = _ := by
        have e : (root a)^6 = a^2 := by rw [show 6 = 3*2 from rfl,pow_mul,root_cube ha]
        calc
          _ = L^12*(root a)^6*(δ^3*D) := by rw [e]
          _ = _ := by ring
  have hw := quartic (by positivity) hD (by positivity) hy
  change _ ≤ 3*L^4*δ*(root a)^2+D
  linarith only [hw]

end CondensedAnalytic.LiquidTheory.Price
