module
public import CongruentNumbersAndThetaLifting.TunnellReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

variable {n : ℕ} {x y : ℚ}

theorem height_pos (a : ℚ) : 0 < heightQ a :=
  a.den_pos.trans_le (le_max_right _ _)

theorem fraction_bound {a b : ℤ} (hb : b ≠ 0) {K : ℕ}
    (ha : a.natAbs ≤ K) (h : b.natAbs ≤ K) : heightQ ((a:ℚ)/b) ≤ K := by
  rw [← Rat.divInt_eq_div]
  unfold heightQ
  apply max_le
  · by_cases hz : a = 0
    · simp [hz]
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))).trans ha
  · have e := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
    rw [Int.natAbs_natCast] at e
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) e).trans h

theorem height_product (a b : ℚ) : heightQ (a*b) ≤ heightQ a * heightQ b := by
  have e : a*b = ((↑(a.num*b.num) : ℚ) / (↑((a.den:ℤ)*b.den) : ℚ)) := by
    push_cast; rw [← div_mul_div_comm, a.num_div_den,b.num_div_den]
  rw [e]
  have := a.den_pos; have := b.den_pos
  apply fraction_bound (by positivity)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)

theorem height_quotient (a : ℚ) (hb : y ≠ 0) : heightQ (a/y) ≤ heightQ a * heightQ y := by
  have e : a/y = ((↑(a.num*(y.den:ℤ)) : ℚ) / (↑((a.den:ℤ)*y.num) : ℚ)) := by
    push_cast
    rw [← div_mul_div_comm, a.num_div_den, div_eq_mul_inv a]
    congr 1
    rw [← inv_div, y.num_div_den]
  rw [e]
  have hb' := Rat.num_ne_zero.mpr hb
  have := a.den_pos
  apply fraction_bound (mul_ne_zero (by positivity) hb')
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)

theorem height_sum (a b : ℚ) : heightQ (a+b) ≤ 2*heightQ a*heightQ b := by
  have := a.den_pos; have := b.den_pos
  have e : a+b = ((↑(a.num*b.den+(a.den:ℤ)*b.num) : ℚ) / (↑((a.den:ℤ)*b.den) : ℚ)) := by
    push_cast
    rw [← Rat.mul_den_eq_num,← Rat.mul_den_eq_num b]
    field_simp
  rw [e]
  apply fraction_bound (by positivity)
  · apply le_trans (Int.natAbs_add_le _ _)
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [mul_assoc,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
      (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [mul_assoc,two_mul]
    exact (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)).trans (Nat.le_add_right _ _)

theorem height_neg (a : ℚ) : heightQ (-a) = heightQ a := by
  simp [heightQ]

theorem height_abs (a : ℚ) : heightQ |a| = heightQ a := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,height_neg]

theorem height_nat (hn : 0 < n) : heightQ n = n := by
  simp [heightQ,show 1 ≤ n by omega]

theorem height_square (a : ℚ) : heightQ (a^2) = heightQ a ^ 2 := by
  simp only [heightQ,Rat.num_pow,Rat.den_pow,Int.natAbs_pow]
  rcases le_total a.num.natAbs a.den with h|h
  · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h 2)]
  · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h 2)]

theorem ordinate_bound (hn : 0 < n) (h : OnCubic n 0 x y) :
    heightQ y ≤ 2*n*heightQ x^2 := by
  have he : y^2 = x*(x^2 + -((n:ℚ)^2)) := by simpa [OnCubic,sub_eq_add_neg] using h
  have e := (height_product x (x^2 + -((n:ℚ)^2))).trans
    (Nat.mul_le_mul_left _ (height_sum (x^2) (-((n:ℚ)^2))))
  rw [← he,height_square,height_neg,height_square,height_square,height_nat hn] at e
  have f : heightQ y^2 ≤ (2*n*heightQ x^2)^2 := by
    apply e.trans
    calc
      _ = 2*n^2*heightQ x^3 := by ring
      _ ≤ 4*n^2*heightQ x^4 := Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (height_pos _) (by decide))
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp f

def size {t d : ℚ} (T : Triangle t d) : ℕ :=
  max (max (heightQ T.a) (heightQ T.b)) (heightQ T.c)

theorem triangle_height (hn : 0 < n) (h : OnCubic n 0 x y) (hy : y ≠ 0) :
    size (fromPoint (by simpa using hn : |(0:ℚ)| < n) h hy) ≤ 4*n^3*heightQ x^4 := by
  have e := ordinate_bound hn h
  have a := (height_quotient y (nonzero_x h hy)).trans (Nat.mul_le_mul_right _ e)
  have b := (height_quotient (2*n*x) hy).trans (Nat.mul_le_mul
    ((height_product (2*n) x).trans (Nat.mul_le_mul_right _ (height_product 2 n))) e)
  have c := (height_quotient (x^2 + (n:ℚ)^2) hy).trans
    (Nat.mul_le_mul (height_sum (x^2) ((n:ℚ)^2)) e)
  rw [show heightQ 2 = 2 by decide,height_nat hn] at b
  rw [height_square,height_square,height_nat hn] at c
  simp only [size, fromPoint, height_abs, zero_pow (by decide : 2 ≠ 0),sub_zero,max_le_iff]
  refine ⟨⟨a.trans ?_,b.trans ?_⟩,c.trans (by apply le_of_eq; ring)⟩
  · calc
      _ = 2*n*heightQ x^3 := by ring
      _ ≤ 4*n^3*heightQ x^4 := Nat.mul_le_mul
        (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
        (Nat.pow_le_pow_right (height_pos _) (by decide))
  · calc
      _ = 4*n^2*heightQ x^3 := by ring
      _ ≤ 4*n^3*heightQ x^4 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide)))
        (Nat.pow_le_pow_right (height_pos _) (by decide))

theorem log_height (hn : 0 < n) (h : OnCubic n 0 x y) (hy : y ≠ 0) :
    Real.log (size (fromPoint (by simpa using hn : |(0:ℚ)| < n) h hy)) ≤
      4*Real.log (heightQ x) + Real.log (4*(n:ℝ)^3) := by
  have hp : 0 < size (fromPoint (by simpa using hn : |(0:ℚ)| < n) h hy) :=
    (height_pos _).trans_le (le_max_right _ _)
  have hx := height_pos x
  have ht := Real.log_le_log (show (0:ℝ) < _ by exact_mod_cast hp)
    (Nat.cast_le.mpr (triangle_height hn h hy))
  push_cast at ht
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at ht
  simpa [add_comm] using ht

theorem effective_minimum (hn : 0 < n) (B : StrongBSD n 0) {H : ℕ}
    (G : EffectiveGenerators n 0 B.rank H) (hc : Congruent n) :
    ∃ T : Triangle n 0, size T ≤ 4*n^3*H^4 ∧ ∀ U : Triangle n 0, size T ≤ size U := by
  classical
  let i : Fin B.rank := ⟨0,(rank_congruent hn B).mp hc⟩
  obtain ⟨x,y,e,hy,hx⟩ := infinite_affine (G.infiniteOrder i)
  have h := G.ceiling i
  rw [hx] at h
  have b := (triangle_height hn (affine_eq.mp e.1) hy).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4))
  have hmin : ∃ m, ∃ T : Triangle n 0, size T = m := ⟨_,hc.some,rfl⟩
  obtain ⟨T,he⟩ := Nat.find_spec hmin
  have small (U : Triangle n 0) : size T ≤ size U := by
    rw [he]
    exact Nat.find_min' hmin ⟨U,rfl⟩
  exact ⟨T,(small _).trans b,small⟩

#print axioms height_pos
#print axioms fraction_bound
#print axioms height_product
#print axioms height_quotient
#print axioms height_sum
#print axioms height_neg
#print axioms height_abs
#print axioms height_nat
#print axioms height_square
#print axioms ordinate_bound
#print axioms triangle_height
#print axioms log_height
#print axioms effective_minimum

end CongruentNumbersAndThetaLifting
