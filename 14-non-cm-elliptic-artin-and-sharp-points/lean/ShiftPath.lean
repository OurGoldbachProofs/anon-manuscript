import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace ShiftPath
open Real Finset

theorem edge (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ b/a*x^2 + a/b*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

theorem pathSum (n : ℕ) (x u : ℕ → ℝ) (d : ℝ)
    (h : ∀ i ≤ n, 0 < u i)
    (s : u 1 = d * u 0)
    (r : ∀ i < n, u i + u (i+2) = d * u (i+1)) :
    2*(∑ i ∈ range n, x i*x (i+1)) + u (n+1)/u n*x n^2 ≤
      d * ∑ i ∈ range (n+1), x i^2 := by
  induction n with
  | zero =>
    have h0 := h 0 (by omega)
    simp [s, mul_div_cancel_right₀ _ h0.ne']
  | succ n ih =>
    have h0 := h n (by omega)
    have h1 := h (n+1) le_rfl
    have he := edge _ _ (x n) (x (n+1)) h0 h1
    have eq : u n/u (n+1)+u (n+2)/u (n+1)=d := by
      rw [← add_div,r n (by omega),mul_div_cancel_right₀ _ h1.ne']
    have ih' := ih (fun i hi => h i (by omega)) (fun i hi => r i (by omega))
    rw [sum_range_succ, sum_range_succ (fun i => x i ^ 2)]
    linear_combination ih' + he + x (n+1)^2 * eq

theorem eigen (n : ℕ) (u : ℕ → ℝ) (d : ℝ)
    (s : u 1 = d * u 0)
    (r : ∀ i < n, u i + u (i+2) = d * u (i+1)) :
    2*(∑ i ∈ range n, u i*u (i+1)) + u (n+1)*u n =
      d * ∑ i ∈ range (n+1), u i^2 := by
  induction n with
  | zero => simp [s]; ring
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun i => u i ^ 2)]
    linear_combination ih (fun i hi => r i (by omega)) + u (n+1) * r n (by omega)

noncomputable def theta (n : ℕ) := π / ((n : ℝ)+2)
noncomputable def vec (n i : ℕ) := sin (((i : ℝ)+1) * theta n)

theorem identities (n : ℕ) :
    (∀ i ≤ n, 0 < vec n i) ∧ vec n (n+1) = 0 ∧
    vec n 1 = 2*cos (theta n) * vec n 0 ∧
    (∀ i < n, vec n i + vec n (i+2) = 2*cos (theta n) * vec n (i+1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    apply sin_pos_of_pos_of_lt_pi
    · unfold theta; positivity
    · unfold theta
      have h : (i : ℝ) ≤ n := by exact_mod_cast hi
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h pi_pos.le, pi_pos]
  · unfold vec theta
    rw [Nat.cast_add,Nat.cast_one,show (n : ℝ)+1+1=n+2 by ring,
      mul_div_cancel₀ _ (by positivity : (n : ℝ)+2 ≠ 0), sin_pi]
  · norm_num [vec, sin_two_mul]
    ring
  · intro i _
    let y := ((i : ℝ)+2)*theta n
    unfold vec
    push_cast
    rw [show ((i : ℝ)+1)*theta n=y-theta n by unfold y; ring,
        show ((i : ℝ)+2+1)*theta n=y+theta n by unfold y; ring, sin_sub, sin_add]
    unfold y
    rw [show (i : ℝ)+1+1=i+2 by ring]
    ring

theorem cosine (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ range n, x i * x (i+1)) ≤ cos (π / ((n : ℝ)+2)) *
        ∑ i ∈ range (n+1), x i^2 := by
  obtain ⟨a,b,c,d⟩ := identities n
  have e := pathSum n x _ _ a c d
  rw [b,zero_div,zero_mul,add_zero] at e
  unfold theta at e
  linarith only [e]

theorem attained (n : ℕ) :
    (∑ i ∈ range n, vec n i * vec n (i+1)) = cos (theta n) *
        ∑ i ∈ range (n+1), vec n i^2 := by
  obtain ⟨_,b,c,d⟩ := identities n
  have e := eigen n _ _ c d
  rw [b,zero_mul,add_zero] at e
  linarith only [e]

end ShiftPath

#print axioms ShiftPath.edge
#print axioms ShiftPath.pathSum
#print axioms ShiftPath.eigen
#print axioms ShiftPath.identities
#print axioms ShiftPath.cosine
#print axioms ShiftPath.attained
