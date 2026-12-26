import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

namespace TriangleSigns

def U (m x : ℝ) := (2*m-x)^2*(3*m-x)
def P (a b c : ℝ) := a^3*(b+c-a)^2*((b+c-a)^2-b*c)

-- Homogeneous expansion in the two successive gaps and the remaining slack.
theorem gaps (y z t : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    let a := y+z+t
    let b := a+y
    let c := b+z
    0 ≤ -((b+c-a)^2*((b+c-a)^2-b*c)*U a b*U a c +
        2*P b c a*U a c + 2*P c a b*U a b) := by
  dsimp [U,P]
  ring_nf
  positivity

theorem anchor (a b c : ℝ) (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c) (ht : c < 2*a) :
    P a b c*U a b*U a c + P b c a*U a a*U a c + P c a b*U a a*U a b ≤ 0 := by
  have h := gaps (b-a) (c-b) (2*a-c) (by linarith) (by linarith) (by linarith)
  dsimp only at h
  rw [show b-a+(c-b)+(2*a-c) = a by ring, show a+(b-a) = b by ring,
    show b+(c-b) = c by ring] at h
  rw [show U a a = 2*a^3 by unfold U; ring]
  unfold P at *
  linarith only [mul_nonneg (show 0 ≤ a^3 by positivity) h]

theorem order (m a b c : ℝ) (hm : 0 < m) (ha : m ≤ a) 
    (hc : b ≤ c) (ht : c < 2*m) : U m c * U a b ≤ U m b * U a c := by
  have h (k : ℝ) (hk : 2 ≤ k) : (k*m-c)*(k*a-b) ≤ (k*m-b)*(k*a-c) := by
    linarith only [mul_nonneg (show 0 ≤ k by linarith) (mul_nonneg (sub_nonneg.mpr ha)
      (sub_nonneg.mpr hc))]
  have h5 : 0 < 3*m-c := by linarith
  have h6 : 0 < 3*a-b := by linarith
  have h3 : 0 < 2*m-c := by linarith
  have h4 : 0 < 2*a-b := by linarith
  unfold U
  convert mul_le_mul (pow_le_pow_left₀ (mul_nonneg h3.le h4.le) (h 2 le_rfl) 2)
    (h 3 (by norm_num)) (by positivity) (sq_nonneg _) using 1 <;> ring

theorem signs (m a b c : ℝ) (hm : 0 < m) (ha : m ≤ a) (hb : a ≤ b)
    (hc : b ≤ c) (ht : c < 2*m) :
    P a b c*U m b*U m c + P b c a*U m a*U m c + P c a b*U m a*U m b ≤ 0 := by
  have hu (n x : ℝ) (hn : m ≤ n) (hx : x ≤ c) : 0 < U n x := by
    unfold U
    have h1 : 0 < 2*n-x := by linarith
    have h2 : 0 < 3*n-x := by linarith
    positivity
  have hpa : 0 ≤ P a b c := by
    have ha' : 0 < a := by linarith
    have hz : 0 ≤ (b+c-a)^2-b*c := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ c by linarith),
        sq_nonneg (b-a),mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c by linarith)]
    unfold P
    positivity
  have hpc : P c a b ≤ 0 := by
    have hz : (a+b-c)^2-a*b ≤ 0 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ a+(a+b-c) by linarith),
        mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ a by linarith)]
    unfold P
    exact mul_nonpos_of_nonneg_of_nonpos (by have : 0 < c := by linarith
                                             positivity) hz
  have h1 := mul_le_mul_of_nonneg_left (order m a a b hm ha hb (by linarith))
    (mul_nonneg hpa (mul_nonneg (hu m c le_rfl le_rfl).le (hu a c ha le_rfl).le))
  have h2 := mul_le_mul_of_nonpos_left (order m a b c hm ha hc ht)
    (mul_nonpos_of_nonpos_of_nonneg hpc
      (mul_nonneg (hu m a le_rfl (hb.trans hc)).le (hu a a ha (hb.trans hc)).le))
  have h3 := mul_nonpos_of_nonpos_of_nonneg (anchor a b c (by linarith) hb hc (by linarith))
    (mul_nonneg (hu m a le_rfl (hb.trans hc)).le (hu m c le_rfl le_rfl).le)
  apply nonpos_of_mul_nonpos_right _ (mul_pos (hu a a ha (hb.trans hc)) (hu a c ha le_rfl))
  linarith only [h1,h2,h3]

-- Bias each coefficient by half the radix. Dividing recovers the exact tail.
def code (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::l => x + b + (2*b)*code b l

def valid (b : ℤ) : ℕ → ℤ → Prop
  | 0, v => v = 0
  | n+1, v => b ≤ v % (2*b) ∧ valid b n (v / (2*b))

theorem decode (b : ℤ) (hb : 0 < b) (l : List ℤ)
    (h : ∀ x ∈ l, -b ≤ x ∧ x < b) :
    valid b l.length (code b l) ↔ ∀ x ∈ l, 0 ≤ x := by
  induction l with
  | nil => simp [valid,code]
  | cons x l ih =>
    have hh := h x (by simp)
    have d := Int.ediv_eq_zero_of_lt (show 0 ≤ x+b by omega) (show x+b < 2*b by omega)
    have r := Int.emod_eq_of_lt (show 0 ≤ x+b by omega) (show x+b < 2*b by omega)
    rw [List.length_cons,valid,code,Int.add_mul_emod_self_left,r,
        Int.add_mul_ediv_left _ _ (by omega : 2*b ≠ 0),d,zero_add,
        ih (fun v hv => h v (List.mem_cons_of_mem x hv))]
    simp

end TriangleSigns

#print axioms TriangleSigns.gaps
#print axioms TriangleSigns.anchor
#print axioms TriangleSigns.order
#print axioms TriangleSigns.signs
#print axioms TriangleSigns.decode
