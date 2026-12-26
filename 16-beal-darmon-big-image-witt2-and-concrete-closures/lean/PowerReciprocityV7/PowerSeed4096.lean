import PowerReciprocityV3.PowerTools

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace DyadicAltitude4096
open PowerReciprocity

abbrev P : ℕ := 357201625897142170865812941409779214569892025715836316002305571260414826825530413744691744439623774073965666279304458601668015270634245828893287844680635085138624804235207719244012510347675989015353275825792906462681405405814473745488665350644623720243577464730272974602775177679759196297707853026963333360648193

/-- A block of three binary squarings between reductions. -/
def blocks (a : ℕ) : ℕ → ℕ
  | 0 => a % P
  | k+1 => (blocks a k)^8 % P

theorem blocks_correct (a k : ℕ) : a^(8^k) ≡ blocks a k [MOD P] := by
  induction k with
  | zero => rw [pow_zero, pow_one, blocks]; exact (Nat.mod_modEq _ _).symm
  | succ k ih =>
    rw [pow_succ, pow_mul, blocks]
    exact (ih.pow 8).trans (Nat.mod_modEq _ _).symm

theorem lucasThree : Nat.Prime P := by
  have eq : P-1 = 1987 * 2^1024 := by decide
  have key : (3:ℕ)^(8^341) ≡ 246979824788082842897428442714027277144373933618815233901275313537468382562749609047183298803505790074516751287176067674720129187299019837179409950208885314418172544958899886023608857082495687188898828234713494388858620777391445125508395681319140141832622486979358189433287015282910601808600324113385749497051933 [MOD P] :=
    (blocks_correct 3 341).trans (by decide +kernel)
  have h₂ : (3:ℕ)^((P-1)/2) ≡ P-1 [MOD P] := by
    rw [show (P-1)/2 = 8^341*1987 by decide, pow_mul]
    exact (key.pow 1987).trans ((residueStep_correct _ _ (k := 11)
      (by decide)).trans (by decide +kernel))
  have h : (3:ℕ)^(P-1) ≡ 1 [MOD P] := by
    rw [show P-1 = (P-1)/2*2 by decide, pow_mul]
    exact (h₂.pow 2).trans (by decide +kernel)
  have hc : (3:ℕ)^((P-1)/1987) ≡ 163360370536705418531964121628973509372395372705349813765725420394214976043259503716108992862434131505736508781042998511757559915630374451474477480849201871211974974541668571056698161776841724497020993272217084790661579982341875225028611967733717700827708325336812169748058007680805303252096320184469163191881111 [MOD P] := by
    rw [show (P-1)/1987 = 8^341*2 by decide, pow_mul]
    exact (key.pow 2).trans (by decide +kernel)
  apply lucas_primality _ ((3:ℕ) : ZMod P)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [eq] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · rw [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 1987)).mp ha, toField hc]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb), toField h₂]
    decide +kernel

theorem commonBase : (1987:ℕ)^((P-1)/(2*2048)) ≡ P-1 [MOD P] := by
  have key : (1987:ℕ)^(8^337) ≡ 148875042578318545809397775112097283854108411123404334172078393659692629473717158231434846115262720473285210766683718282531940472767518151533063524257394576569657467660348697767971850422855179695933738664921000972812080300067793332703376348426060552147602805671012006032352936013232251711975426836151929810324498 [MOD P] :=
    (blocks_correct 1987 337).trans (by decide +kernel)
  rw [show (P-1)/(2*2048) = 8^337*3974 by decide, pow_mul]
  exact (key.pow 3974).trans ((residueStep_correct _ _ (k := 12)
    (by decide)).trans (by decide +kernel))

theorem factorCharacter {m n a b : ℕ} (j : ℕ)
    (hp : a^2 ≡ 1 [MOD m]) (he : n = 2*(n/2)) (hc : b^n ≡ a [MOD m]) :
    (a*b^j)^n ≡ a^j [MOD m] := by
  have hm : a^n ≡ 1 [MOD m] := by
    conv_lhs => rw [he, pow_mul]
    simpa only [one_pow] using hp.pow (n/2)
  rw [mul_pow, ← pow_mul, Nat.mul_comm j _, pow_mul]
  simpa only [one_mul] using hm.mul (hc.pow j)

theorem oddSign {m a : ℕ} (j : ℕ) (hp : a^2 ≡ 1 [MOD m]) (hj : Odd j) :
    a^j ≡ a [MOD m] := by
  obtain ⟨j, rfl⟩ := hj
  rw [pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (hp.pow j).mul_right a

theorem topCharacter :
    ((P-1)*1987^(2048-1))^((P-1)/(2*2048)) ≡ P-1 [MOD P] := by
  have h : (P-1)^2 ≡ 1 [MOD P] := by decide +kernel
  exact (factorCharacter (2048-1) h (by decide) commonBase).trans (oddSign (2048-1) h ⟨1023,rfl⟩)

theorem previousCharacter :
    ((P-1)*1987^1023)^((P-1)/2048) ≡ 1 [MOD P] := by
  have h : (P-1)^2 ≡ 1 [MOD P] := by decide +kernel
  rw [show (P-1)/2048 = (P-1)/(2*2048)*2 by decide, pow_mul]
  exact (((factorCharacter 1023 h (by decide) commonBase).trans (oddSign 1023 h ⟨511,rfl⟩)).pow 2).trans h

#print axioms oddSign
#print axioms blocks_correct
#print axioms commonBase
#print axioms factorCharacter
theorem descentData : Certificate P 1 1987 2048 := by
  have hf : (P*1).primeFactorsList = [P] := by
    rw [mul_one, Nat.primeFactorsList_prime lucasThree]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp lucasThree).squarefree
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · decide +kernel
  · rw [hf]
    simp only [List.mem_singleton]
    rintro p rfl
    decide +kernel
  · rw [hf]
    simp only [List.mem_singleton]
    rintro p rfl
    decide +kernel
  · rw [hf, List.map_singleton, List.prod_singleton]
    apply toPowerSign _ (by decide)
    exact topCharacter

theorem rationalExclusion (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    P * x ^ (4096*r) - y ^ (4096*s) ≠ 1987 * z ^ (2048*k) := by
  simpa using allMultipliers descentData (by decide) (by exact ⟨1024,rfl⟩)
    r s k (y := y) hx hz

theorem oddReduction {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ≠ 0 ∧ (P : ZMod p) - 1 = 1987 * z^2048 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 11 (by decide) hp
  change z^2048 = 2^(1024:ℕ) at hz
  refine ⟨z, ?_, ?_⟩
  · have h₂ : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    intro h
    rw [h,zero_pow (by decide : 2048 ≠ 0)] at hz
    exact pow_ne_zero _ h₂ hz.symm
  · rw [hz, show P = 1987*2^1024+1 by decide]
    push_cast
    ring

theorem strongLiftInput : (P : ℤ) - 1987*2^2048 ≡ 1 [ZMOD (2:ℤ)^25] ∧
    (2047:ℕ)^2 = 4190209 ∧ 4*4190209^2 = (70231405854724:ℕ) := by decide +kernel

#print axioms lucasThree
#print axioms topCharacter
#print axioms previousCharacter
#print axioms descentData
#print axioms rationalExclusion
#print axioms oddReduction
#print axioms strongLiftInput
end DyadicAltitude4096
