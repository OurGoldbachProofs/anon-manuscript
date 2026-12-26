module

public import GRHDeep.LogLOne

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars Finset

/-- Kronecker symbol at a prime, including the supplementary law at 2. -/
def primeSymbol (D : ℤ) (p : ℕ) : ℤ := if p = 2 then ZMod.χ₈ D else jacobiSym D p

namespace Symbol

/-- Restrict to odd denominators to use a single, possibly imprimitive,
modulus for both parities of the discriminant. -/
def oddValue (D : ℤ) (n : ℕ) : ℂ := if Odd n then jacobiSym D n else 0

theorem oddValue_mul (D : ℤ) (m n : ℕ) :
    oddValue D (m*n) = oddValue D m * oddValue D n := by
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · have hm' := Nat.odd_iff.mp hm
      have hn' := Nat.odd_iff.mp hn
      simp only [oddValue, Nat.odd_mul, hm, hn, and_self, ↓reduceIte,
        jacobiSym.mul_right' D (show m ≠ 0 by omega) (show n ≠ 0 by omega), Int.cast_mul]
    · simp [oddValue, Nat.odd_mul, hn]
  simp [oddValue, Nat.odd_mul, hm]

def onResidues (D : ℤ) (z : ZMod (4 * D.natAbs)) : ℂ := oddValue D z.val

theorem onResidues_nat (D : ℤ) (n : ℕ) :
    onResidues D n = oddValue D n := by
  rw [onResidues, ZMod.val_natCast]
  have h : Odd (n % (4 * D.natAbs)) ↔ Odd n := by
    rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd n (show 2 ∣ 4 * D.natAbs by omega)]
  by_cases hn : Odd n
  · rw [oddValue, ite_eq_left (h.mpr hn), oddValue, ite_eq_left hn, ← jacobiSym.mod_right D hn]
  simp [oddValue,h,hn]

theorem nonunit {D : ℤ} {n : ℕ} (hc : ¬ n.Coprime (4 * D.natAbs)) :
    oddValue D n = 0 := by
  rw [oddValue]
  split
  · next hn =>
    have hm := Nat.odd_iff.mp hn
    have : NeZero n := ⟨by omega⟩
    have h : D.gcd n ≠ 1 := by
      intro he
      rw [Int.gcd, Int.natAbs_natCast] at he
      have hd : D.natAbs.Coprime n := he
      exact hc (((Nat.coprime_two_right.mpr hn).pow_right 2).mul_right hd.symm)
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr h, Int.cast_zero]
  · rfl

variable (D : ℤ) [NeZero (4 * D.natAbs)]

def character : DirichletCharacter ℂ (4 * D.natAbs) where
  toFun := onResidues D
  map_one' := by
    change onResidues D 1 = 1
    rw [← Nat.cast_one (R := ZMod (4*D.natAbs)), onResidues_nat]
    simp [oddValue]
  map_mul' := by
    intro a b
    change onResidues D (a*b) = onResidues D a * onResidues D b
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b,
      ← Nat.cast_mul, onResidues_nat, onResidues_nat, onResidues_nat, oddValue_mul]
  map_nonunit' := by
    intro a ha
    change onResidues D a = 0
    rw [← ZMod.natCast_zmod_val a, onResidues_nat]
    exact nonunit fun hc => ha (by
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime _ _).mpr hc)

theorem character_nat (n : ℕ) : character D n = oddValue D n := onResidues_nat D n

theorem nonprincipal_of_negative {n : ℕ} (hn : Odd n) (h : jacobiSym D n = -1) :
    character D ≠ 1 := by
  intro he
  have ht := character_nat D n
  rw [he, oddValue, ite_eq_left hn, h, Int.cast_neg, Int.cast_one] at ht
  by_cases hu : IsUnit (n : ZMod (4*D.natAbs))
  · rw [MulChar.one_apply hu] at ht
    norm_num at ht
  rw [MulChar.map_nonunit _ hu] at ht
  norm_num at ht

theorem odd_factor {m : ℕ} (hm : Squarefree m) (h : 2 < m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  rcases eq_or_ne p 2 with rfl | hp'
  · obtain ⟨r,rfl⟩ := hpm
    have hc := Nat.coprime_of_squarefree_mul hm
    obtain ⟨t,ht,htr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    refine ⟨t,ht,?_,dvd_mul_of_dvd_right htr _⟩
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) htr
  exact ⟨p,hp,hp',hpm⟩

/-- Isolate one odd prime by CRT. All other factors see denominator
1 modulo four times their product. -/
theorem witness_factor {m : ℕ} (hm : Squarefree m) (h : 2 < m) :
    ∃ n : ℕ, n % 4 = 1 ∧ jacobiSym m n = -1 := by
  obtain ⟨p,hp,hp',r,rfl⟩ := odd_factor hm h
  have hpodd := hp.odd_of_ne_two hp'
  have hc : p.Coprime (4*r) :=
    ((Nat.coprime_two_right.mpr hpodd).pow_right 2).mul_right (Nat.coprime_of_squarefree_mul hm)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp')
  obtain ⟨n,hn,hr⟩ := Nat.chineseRemainder hc u.val 1
  have h4 : n % 4 = 1 := hr.of_dvd (dvd_mul_right _ _)
  have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)
  have hr0 : r ≠ 0 := by intro e; simp [e] at h
  have he : jacobiSym (r:ℤ) n = 1 := by
    rw [jacobiSym.mod_right _ ho, Int.natAbs_natCast, show n % (4*r) = 1 % (4*r) from hr,
      Nat.mod_eq_of_lt (by omega : 1 < 4*r), jacobiSym.one_right]
  have ht : jacobiSym (n:ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff' n u.val p).mpr hn, ZMod.natCast_zmod_val]
    exact hu
  exact ⟨n,h4,by rw [Nat.cast_mul,jacobiSym.mul_left,
    jacobiSym.quadratic_reciprocity_one_mod_four' hpodd h4,he,ht,mul_one]⟩

theorem witness_squarefree {d : ℤ} (hd : Squarefree d.natAbs) (hs : ¬ IsSquare d) :
    ∃ n : ℕ, Odd n ∧ jacobiSym d n = -1 := by
  by_cases h : 2 < d.natAbs
  · obtain ⟨n,h4,he⟩ := witness_factor hd h
    have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)
    refine ⟨n,ho,?_⟩
    rcases Int.natAbs_eq d with e|e
    · exact e.symm ▸ he
    · rw [e,jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four h4,one_mul]
      exact he
  have hn := hd.ne_zero
  have hp : d = -1 ∨ d = 2 ∨ d = -2 := by
    have h1 : d ≠ 1 := fun he => hs (he.symm ▸ IsSquare.one)
    omega
  have h3 : Odd (3:ℕ) := by decide
  rcases hp with rfl | rfl | rfl
  · exact ⟨3,h3,by rw [jacobiSym.at_neg_one h3]; rfl⟩
  · exact ⟨3,h3,by rw [jacobiSym.at_two h3]; rfl⟩
  · have h5 : Odd (5:ℕ) := by decide
    exact ⟨5,h5,by rw [jacobiSym.at_neg_two h5]; rfl⟩

theorem nonprincipal (hs : ¬ IsSquare D)
    (hd : Squarefree D.natAbs ∨ ∃ d : ℤ, D = 4*d ∧ Squarefree d.natAbs) :
    character D ≠ 1 := by
  rcases hd with hd|⟨d,he,hd⟩
  · obtain ⟨n,hn,h⟩ := witness_squarefree hd hs
    exact nonprincipal_of_negative D hn h
  have h : ¬ IsSquare d := by
    rintro ⟨r,hr⟩
    exact hs ⟨2*r,by rw [he,hr]; ring⟩
  obtain ⟨n,hn,hn'⟩ := witness_squarefree hd h
  apply nonprincipal_of_negative D hn
  rw [he,jacobiSym.mul_left,jacobiSym.at_four hn,hn',one_mul]

theorem prime_correction (x : ℝ) (hx : 4 ≤ x) :
    ‖((∑ p ∈ Nat.primesLE ⌊x⌋₊, (primeSymbol D p : ℝ) * Real.log p : ℝ) : ℂ) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, character D p * (Real.log p : ℂ)‖ ≤ 1 := by
  have h2 : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (by push_cast; linarith), Nat.prime_two⟩
  rw [Complex.ofReal_sum, ← sum_sub_distrib, sum_eq_single_of_mem 2 h2]
  · rw [character_nat, oddValue, ite_eq_right (by decide : ¬Odd (2:ℕ)), zero_mul, sub_zero,
      primeSymbol, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hu : |(ZMod.χ₈ D : ℝ)| ≤ 1 := by
      rcases ZMod.isQuadratic_χ₈ D with h|h|h <;> simp [h]
    have hl : |Real.log (↑(2:ℕ):ℝ)| ≤ 1 := by
      push_cast
      rw [abs_le]
      constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
    exact (mul_le_mul hu hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro p hp hne
    rw [primeSymbol, ite_eq_right hne, Complex.ofReal_mul, Complex.ofReal_intCast,
      character_nat, oddValue, ite_eq_left ((Nat.mem_primesLE.mp hp).2.odd_of_ne_two hne), sub_self]

end Symbol

/-- Covers every nonsquare fundamental discriminant. In fact no congruence
condition is needed on the squarefree part, and the term at 2 is included. -/
theorem discriminant_prime_log_sum (hg : PrimitiveGRH) (D : ℤ) (hs : ¬ IsSquare D)
    (hd : Squarefree D.natAbs ∨ ∃ d : ℤ, D = 4*d ∧ Squarefree d.natAbs)
    (x : ℝ) (hx : 4 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (primeSymbol D p : ℝ) * Real.log p| ≤
      10^18 * Real.sqrt x * Real.log (3 * (D.natAbs:ℝ) * x)^2 := by
  have hD : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h => hs ⟨0,by simp [h]⟩)
  have : NeZero (4 * D.natAbs) := ⟨by positivity⟩
  have h1 : (1:ℝ) ≤ D.natAbs := by exact_mod_cast Nat.pos_of_ne_zero hD
  let y := 3 * (D.natAbs:ℝ) * x
  have hy : 4 ≤ y := hx.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hl := one_le_log hy
  have hr := Real.one_le_sqrt.mpr (show 1 ≤ x by linarith)
  have ht : Real.log (3 * (↑(4 * D.natAbs : ℕ):ℝ) * x) ≤ 2 * Real.log y := by
    rw [show 3 * (↑(4 * D.natAbs : ℕ):ℝ) * x = 4*y by unfold y; push_cast; ring,
      Real.log_mul (by norm_num) (by linarith), two_mul]
    exact add_le_add (Real.log_le_log (by norm_num) hy) le_rfl
  have hp : 0 ≤ Real.log (3 * (↑(4 * D.natAbs : ℕ):ℝ) * x) := by
    apply Real.log_nonneg
    push_cast
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hc := nonprincipal_prime_log_sum (Symbol.character D) hg (Symbol.nonprincipal D hs hd) x hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (Symbol.prime_correction D x hx) hc).trans ?_)
  change _ ≤ 10^18 * Real.sqrt x * Real.log y^2
  calc
    _ ≤ 1 + (10^17 + 2) * Real.sqrt x * (2 * Real.log y)^2 := by gcongr
    _ ≤ _ := by linarith only [one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (n := 2) hl)]

end
end GRHDeep
