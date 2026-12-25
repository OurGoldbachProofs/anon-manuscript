import GfeReciprocity.QuarticDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GfeReciprocity.Descent

variable {a b c n : ℕ}

/-- With n = 2^(j+1), every power-of-two step uses a local character of
order 2^(j+2) and the same global quadratic reciprocity computation. -/
theorem twoPowerDescent (j : ℕ) (cert : Certificate a b c (2^(j+1)))
    (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    a * x ^ (2^(j+2)*r) - b * y ^ (2^(j+2)*s) ≠ c * z ^ (2^(j+1)*k) := by
  have hn : 2 ≤ 2^(j+1) := by
    rw [pow_succ', two_mul]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have hev : Even (2^(j+1)) := by rw [pow_succ']; exact even_two_mul _
  rw [pow_succ' 2 (j+1)]
  exact allMultipliers cert hn hev r s k hx hz

theorem octicCertificate : Certificate 17 113 79 4 := by
  have hf : (17*113 : ℕ).primeFactorsList = [17,113] := by
    decide +kernel
  constructor
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hf]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> decide +kernel
  · rw [hf]
    decide +kernel

theorem octicSeed (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    17 * x ^ (8*r) - 113 * y ^ (8*s) ≠ 79 * z ^ (4*k) := by
  simpa using twoPowerDescent 1 octicCertificate r s k (y := y) hx hz

theorem sixteenthCertificate : Certificate 17 1297 838 8 := by
  have hf : (17*1297 : ℕ).primeFactorsList = [17,1297] := by
    decide +kernel
  constructor
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hf]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> decide +kernel
  · rw [hf]
    decide +kernel

theorem sixteenthSeed (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    17 * x ^ (16*r) - 1297 * y ^ (16*s) ≠ 838 * z ^ (8*k) := by
  simpa using twoPowerDescent 2 sixteenthCertificate r s k (y := y) hx hz

/-- Neither test is the result of merely substituting even powers in
the previous obstruction: the lower character products both equal 1. -/
theorem lowerProducts :
    ((17*113 : ℕ).primeFactorsList.map (powerSign 17 113 79 2)).prod = 1 ∧
    ((17*1297 : ℕ).primeFactorsList.map (powerSign 17 1297 838 4)).prod = 1 := by
  decide +kernel

theorem powerSignCongr {t p : ℕ} (h : t ≡ 1 [MOD p]) :
    powerSign a b (c*t) n p = powerSign a b c n p := by
  have H : ((c*t : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD p] := by
    rw [Int.natCast_modEq_iff]
    simpa using h.mul_left c
  have he := ((H.pow (n-1)).mul_left ((a:ℤ)-b)).pow ((p-1)/(2*n))
  unfold Int.ModEq at he
  unfold powerSign
  rw [he]

theorem extendCertificate {t : ℕ} (h : Certificate a b c n)
    (ht : Squarefree t) (hab : (a*b).Coprime t) (hc : c.Coprime t)
    (hm : t ≡ 1 [MOD a*b]) : Certificate a b (c*t) n := by
  refine ⟨h.abSquarefree, (Nat.squarefree_mul hc).mpr ⟨h.cSquarefree, ht⟩,
    h.coprime.mul_right hab, h.two, h.split, ?_⟩
  rw [← h.negative]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  exact powerSignCongr (hm.of_dvd (Nat.dvd_of_mem_primeFactorsList hp))

#print axioms twoPowerDescent
#print axioms octicCertificate
#print axioms octicSeed
#print axioms sixteenthCertificate
#print axioms sixteenthSeed
#print axioms lowerProducts
#print axioms powerSignCongr
#print axioms extendCertificate

end GfeReciprocity.Descent
