import AlgebraicLifting.Core.F64Rigidity
import AlgebraicLifting.Core.F64Table

/-! # Soundness of the six-bit coefficient table in the quotient field -/
noncomputable section
namespace AlgebraicLifting.Core.F64.Table

def decode (x : ℕ) : K :=
  bit (x.testBit 0) + bit (x.testBit 1) * g + bit (x.testBit 2) * g^2 +
  bit (x.testBit 3) * g^3 + bit (x.testBit 4) * g^4 + bit (x.testBit 5) * g^5

theorem bit_xor (x y : Bool) : bit (x ^^ y) = bit x + bit y := by
  cases x <;> cases y <;> simp [bit,CharTwo.add_self_eq_zero]

theorem xor_decode (x y : ℕ) : decode (x ^^^ y) = decode x + decode y := by
  simp only [decode, Nat.testBit_xor, bit_xor]
  ring

theorem advance (n : ℕ) : decode (word (n+1)) = decode (word n) * g := by
  have h := transition ⟨n%63,by omega⟩
  have h₀ : word (n % 63) = word n := by simp [word]
  have h₁ : word (n % 63 + 1) = word (n+1) := by simp [word, Nat.mod_add_mod]
  simp only [h₀,h₁] at h
  obtain ⟨a,b,c,d,e,f,_⟩ := h
  rw [decode,decode,a,b,c,d,e,f,bit_xor]
  linear_combination -(bit ((word n).testBit 5)) * rel

theorem word_decode (n : ℕ) : decode (word n) = g^n := by
  induction n with
  | zero =>
    change (1 : K) + 0*g + 0*g^2 + 0*g^3 + 0*g^4 + 0*g^5 = g^0
    simp
  | succ n ih => rw [advance, ih, pow_succ]

theorem line_decode (c b : ℕ) : decode (line c b) = g^c * geom (g^b) := by
  simp only [line, xor_decode, word_decode, pow_add, geom, Fin.sum_univ_three]
  change _ = g^c * ((g^b)^0 + (g^b)^1 + (g^b)^2)
  ring

theorem square_decode (c a b : ℕ) :
    decode (square c a b) = g^c * (geom (g^a) * geom (g^b)) := by
  simp only [square, xor_decode, line_decode, pow_add]
  rw [show geom (g^a) = (g^a)^0 + (g^a)^1 + (g^a)^2 by rw [geom,Fin.sum_univ_three]; rfl]
  ring

theorem shift_decode (a : ℕ) (i : Fin 3) : g ^ shift a i = g ^ a / tag i := by
  rw [eq_div_iff (tag_ne _),tag,ω,← pow_mul,← pow_add,shift,
    show a + 21*(3-i.val) + 21*i.val = a+63 by omega,pow_add,g63,mul_one]

theorem cell_decode (k i j : Fin 3) : decode (coefficient k i j) = tailValue (k,i,j) := by
  have h₁ : g ^ 62 = g⁻¹ := by
    rw [← one_div,eq_div_iff gn,← pow_succ,g63]
  have h₂ : g ^ 60 = (g^3)⁻¹ := by
    rw [← one_div,eq_div_iff (pow_ne_zero _ gn),← pow_add,g63]
  have h₃ : g ^ 58 = cross₁ := by
    rw [cross₁,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ gn)),← pow_mul,← pow_add,g64]
  have h₄ : g = cross₂ := by
    rw [cross₂,eq_div_iff (pow_ne_zero _ gn),← pow_succ']
  rw [← (checked k i j).1]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;>
    simp only [cell, tailValue, Fin.reduceEq, ↓reduceIte, square_decode, shift_decode,
      coeff, dft, t, ← pow_mul, pow_zero, pow_one, h₁, h₂, ← h₃, ← h₄]

/-- The coefficient list reconstructs the actual polynomial without any
assumption on cancellations or on the values taken by the variables. -/
theorem polynomial (a b : Fin 2) :
    poly a b = MvPolynomial.X a + ∑ u : Tail, MvPolynomial.monomial
      (power a b (some u)) (decode (coefficient u.1 u.2.1 u.2.2)) := by
  rw [poly, Fintype.sum_option]
  simp only [cell_decode, value]
  congr 1
  simp [power, ex, ey, MvPolynomial.X]

theorem zero_decode : decode 0 = 0 := by
  simp [decode, bit]

theorem decode_injective {x y : ℕ} (hx : x < 64) (hy : y < 64) :
    decode x = decode y ↔ x = y := by
  refine ⟨fun h => ?_,fun h => congrArg decode h⟩
  rcases nonzero_cover ⟨x,hx⟩ with hx' | ⟨i,hx'⟩ <;>
    rcases nonzero_cover ⟨y,hy⟩ with hy' | ⟨j,hy'⟩
  · exact hx'.trans hy'.symm
  · change x = 0 at hx'
    change y = word j.val at hy'
    rw [hx',hy',word_decode,zero_decode] at h
    exact False.elim (pow_ne_zero _ gn h.symm)
  · change x = word i.val at hx'
    change y = 0 at hy'
    rw [hx',hy',word_decode,zero_decode] at h
    exact False.elim (pow_ne_zero _ gn h)
  · change x = word i.val at hx'
    change y = word j.val at hy'
    rw [hx',hy',word_decode,word_decode] at h
    rw [hx',hy',primitive.pow_inj i.isLt j.isLt h]

def root (u : Fin 21) := g ^ (3*u.val)

theorem residual_decode (u v : Fin 21) :
    decode (residual u v) = eqn (root u) (root v) := by
  simp only [residual,xor_decode,word_decode,eqn,t,root,← pow_mul,← pow_add]
  rw [show 3*u.val*2 = 6*u.val by omega, show 3*v.val*2 = 6*v.val by omega]

theorem accept_iff (jump : Bool) (u v : Fin 21) :
    accept jump u v = true ↔
    eqn (root u) (root v) + (if jump then g else 0) = 0 ∧ eqn (root v) (root u) = 0 := by
  have h : decode (if jump then 2 else 0) = if jump then g else 0 := by
    cases jump
    · exact zero_decode
    · exact (word_decode 1).trans (pow_one g)
  rw [accept, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    ← decode_injective (census u v).1 (by split <;> decide),
    ← decode_injective (census v u).1 (by decide), h, zero_decode, residual_decode,
    residual_decode,CharTwo.add_eq_zero]

theorem root_index (z : K) (hz : z^21 = 1) : ∃ u, z = root u := by
  have h : IsPrimitiveRoot (g^3) 21 := primitive.pow (by decide) (by decide : 63 = 3 * 21)
  obtain ⟨n,hn,he⟩ := h.eq_pow_of_pow_eq_one hz
  exact ⟨⟨n,hn⟩,he.symm.trans (pow_mul g 3 n).symm⟩

/-- Every torus point reduces to one of the checked entries, whether
or not it solves the equations. -/
theorem table_sound (c : Bool) (x : Point) (j k : Fin 3) (hx : label x = (j,k)) :
    ∃ u v : Fin 21, (x 0 : K) / scale j k = root u ∧ (x 1 : K) / scale k j = root v ∧
      (test c x ↔ ¬ (c ∧ (j,k) = (0,0)) ∧ listed u v = true) := by
  obtain ⟨h₀,h₁⟩ := (label_iff _ _ _).mp hx
  obtain ⟨u,hu⟩ := root_index ((x 0 : K) / scale j k)
    (by rw [div_pow,h₀,scale_tag,div_self (tag_ne _)])
  obtain ⟨v,hv⟩ := root_index ((x 1 : K) / scale k j)
    (by rw [div_pow,h₁,scale_tag,div_self (tag_ne _)])
  refine ⟨u,v,hu,hv,?_⟩
  rw [test_iff _ _ _ _ hx, hu, hv]
  by_cases h : c ∧ (j,k) = (0,0)
  · simpa only [h, ite_true, true_and, not_true_eq_false, false_and,
      (census u v).2.2,Bool.false_eq_true] using (accept_iff true u v).symm
  · simpa only [h, ite_false, not_false_eq_true, true_and, (census u v).2.1,
      Bool.false_eq_true] using (accept_iff false u v).symm

end AlgebraicLifting.Core.F64.Table
