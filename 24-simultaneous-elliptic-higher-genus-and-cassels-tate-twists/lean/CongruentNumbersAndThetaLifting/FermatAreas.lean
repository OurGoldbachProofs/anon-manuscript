module
public import CongruentNumbersAndThetaLifting.DescentFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

variable {a b c n g : ℤ}

/-- An integral right triangle whose area has square class n. -/
structure Scaled (n a b c : ℤ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  triangle : PythagoreanTriple a b c
  square : IsSquare (2*n*a*b)

theorem cancel_scale (hg : g ≠ 0) (hs : IsSquare (a*g^2)) : IsSquare a := by
  obtain ⟨w,hw⟩ := hs
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨w/(g:ℚ),?_⟩
  have hg' : (g:ℚ) ≠ 0 := by exact_mod_cast hg
  field_simp
  rw [← sq] at hw
  exact_mod_cast hw

theorem smaller_primitive (hn : n=1 ∨ n=2 ∨ n=3) (h : Scaled n a b c)
    (hc : a.gcd b = 1) (odd : a%2=1) :
    ∃ A B C : ℤ, Scaled n A B C ∧ C < c := by
  obtain ⟨m,k,ha,hb,he,hco,hpar,hm⟩ := h.triangle.coprime_classification' hc odd h.hc
  have hk : 0 < k := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos hm h'
    nlinarith [h.hb]
  have hmk : k < m := by
    by_contra! h'
    nlinarith [h.ha]
  have hs : IsSquare (n*m*k*(m+k)*(m-k)) := by
    apply cancel_scale (g:=2) (by decide)
    convert h.square using 1
    rw [ha,hb]; ring
  obtain ⟨⟨r,hr,er⟩,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ :=
    factor_squares hn hk hmk (Int.isCoprime_iff_gcd_eq_one.mpr hco) (by omega) hs
  have pq : q < p := by nlinarith
  have hkn : IsSquare (n*k) := by
    apply cancel_scale (g:=r*p*q) (by positivity)
    convert hs using 1
    rw [mul_pow,mul_pow,← er,← ep,← eq]
    ring
  refine ⟨p+q, p-q, 2*r, ⟨by omega,by omega,by omega,?_,?_⟩,?_⟩
  · unfold PythagoreanTriple
    linear_combination -2*ep - 2*eq + 4*er
  · obtain ⟨z,hz⟩ := hkn
    refine ⟨2*z,?_⟩
    linear_combination -2*n*ep + 2*n*eq + 4*hz
  · have : r ≤ m := by nlinarith
    nlinarith [sq_nonneg (m-1)]

theorem smaller_gcd (h : Scaled n a b c) (hc : a.gcd b ≠ 1) :
    ∃ A B C : ℤ, Scaled n A B C ∧ C < c := by
  let g : ℤ := a.gcd b
  have hg : 1 < g := by
    have := Int.gcd_pos_of_ne_zero_left b h.ha.ne'
    unfold g; omega
  have ha : g ∣ a := Int.gcd_dvd_left _ _
  have hb : g ∣ b := Int.gcd_dvd_right _ _
  have he : g ∣ c := h.triangle.gcd_dvd
  have hpos := Int.ediv_pos_of_pos_of_dvd h.hc (by omega) he
  refine ⟨a/g,b/g,c/g,⟨Int.ediv_pos_of_pos_of_dvd h.ha (by omega) ha,
    Int.ediv_pos_of_pos_of_dvd h.hb (by omega) hb,hpos,h.triangle.normalize,?_⟩,?_⟩
  · apply cancel_scale (g:=g) (by omega)
    convert h.square using 1
    linear_combination 2*n*(b/g)*g*(Int.ediv_mul_cancel ha) + 2*n*a*(Int.ediv_mul_cancel hb)
  · nlinarith [Int.ediv_mul_cancel he]

theorem no_scaled (hn : n=1 ∨ n=2 ∨ n=3) (h : Scaled n a b c) : False := by
  suffices ∀ M : ℕ, ∀ x y z : ℤ, z.natAbs = M → Scaled n x y z → False from
    this _ a b c rfl h
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro x y z he H
    have step : ∃ A B C : ℤ, Scaled n A B C ∧ C < z := by
      by_cases hg : x.gcd y = 1
      · rcases H.triangle.even_odd_of_coprime hg with e|e
        · have hs : Scaled n y x z :=
            ⟨H.hb,H.ha,H.hc,H.triangle.symm,by convert H.square using 1; ring⟩
          exact smaller_primitive hn hs (by rw [Int.gcd_comm,hg]) e.2
        · exact smaller_primitive hn H hg e.1
      · exact smaller_gcd H hg
    obtain ⟨A,B,C,h',lt⟩ := step
    have := h'.hc
    exact ih C.natAbs (by omega) A B C rfl h'

theorem clear_triangle (n : ℕ) (T : Triangle n 0) :
    ∃ a b c : ℤ, Scaled n a b c := by
  let g : ℤ := (T.a.den:ℤ)*T.b.den*T.c.den
  let a : ℤ := T.a.num*T.b.den*T.c.den
  let b : ℤ := T.b.num*T.a.den*T.c.den
  let c : ℤ := T.c.num*T.a.den*T.b.den
  have gp : 0 < (g:ℚ) := by
    have := T.a.den_pos; have := T.b.den_pos; have := T.c.den_pos
    unfold g; positivity
  have ha : (a:ℚ) = T.a*g := by
    unfold a g; push_cast; rw [← T.a.mul_den_eq_num]; ring
  have hb : (b:ℚ) = T.b*g := by
    unfold b g; push_cast; rw [← T.b.mul_den_eq_num]; ring
  have hc : (c:ℚ) = T.c*g := by
    unfold c g; push_cast; rw [← T.c.mul_den_eq_num]; ring
  refine ⟨a,b,c,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show 0 < (a:ℚ) by rw [ha]; exact mul_pos T.ha gp)
  · exact_mod_cast (show 0 < (b:ℚ) by rw [hb]; exact mul_pos T.hb gp)
  · exact_mod_cast (show 0 < (c:ℚ) by rw [hc]; exact mul_pos T.hc gp)
  · unfold PythagoreanTriple
    have f : (a:ℚ)*a+b*b=c*c := by
      rw [ha,hb,hc]
      linear_combination (g:ℚ)^2 * T.cosine
    exact_mod_cast f
  · refine ⟨2*n*g,?_⟩
    have f : 2*(n:ℚ)*a*b = (2*(n:ℚ)*g)*(2*(n:ℚ)*g) := by
      rw [ha,hb]
      linear_combination 2*(n:ℚ)*g^2*T.area
    exact_mod_cast f

theorem small_noncongruent (n : ℕ) (hn : n=1 ∨ n=2 ∨ n=3) : ¬Congruent n := by
  rintro ⟨T⟩
  obtain ⟨a,b,c,h⟩ := clear_triangle n T
  exact no_scaled (by omega) h

theorem three_exclusions : ¬Congruent 1 ∧ ¬Congruent 2 ∧ ¬Congruent 3 :=
  ⟨small_noncongruent 1 (by decide),small_noncongruent 2 (by decide),
    small_noncongruent 3 (by decide)⟩

#print axioms cancel_scale
#print axioms smaller_primitive
#print axioms smaller_gcd
#print axioms no_scaled
#print axioms clear_triangle
#print axioms small_noncongruent
#print axioms three_exclusions

end CongruentNumbersAndThetaLifting
