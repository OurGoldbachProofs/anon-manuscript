import PowerReciprocityV3.PowerTools
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 8192
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace DyadicAltitude8192
open PowerReciprocity

abbrev P : ℕ := 1263691888406474318479853823157061131509245746693884572108392897252496589895151137596690166794780485170619938425928978256278557121461646487581232022767287214866029197693570850175707982633486566332046241833732194122327406125582360325196355002917433693911154097752175636092032880086930296313981121462943049865063416178536201193676044569079034360957361051509365171437016434696821117213478923664217561756767917795334572736203014008254168325108451259799897787770261230602674295649247202660882818148828195541634840050531418859354103631184407305750141680581326168131761474301845577230445888468889443850812614543753263391407341569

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

theorem multiplierPrime : Nat.Prime 39103 := by norm_num
#print axioms multiplierPrime

theorem lucasThree : Nat.Prime P := by
  have eq : P-1 = 39103 * 2^2048 := by decide
  have key : (3:ℕ)^(8^682) ≡ 373552433922593706532010810613378273037775416791607355611569954944616991637520492397974137632533987994342795393038086463935971570390947735396971842834179074598865445974788405550765613839759355266738557674544637790968392275683144151716376427632258333894936346553882066679571230717418178059073365921234992054888158335885781865481618670561150862391362374418827645346484846592393713283693801233517760000487091400436341434112890109056227802834954227223944347050080072159393364606061357375732453440133611216303987359309821382941807236477896578294773217670502347383039574668892356704556718419856898777757449257587854750913016042 [MOD P] :=
    (blocks_correct 3 682).trans (by decide +kernel)
  have h₂ : (3:ℕ)^((P-1)/2) ≡ P-1 [MOD P] := by
    rw [show (P-1)/2 = 8^682*78206 by decide, pow_mul]
    exact (key.pow 78206).trans ((residueStep_correct _ _ (k := 17)
      (by decide)).trans (by decide +kernel))
  have h : (3:ℕ)^(P-1) ≡ 1 [MOD P] := by
    rw [show P-1 = (P-1)/2*2 by decide, pow_mul]
    exact (h₂.pow 2).trans (by decide +kernel)
  have hc : (3:ℕ)^((P-1)/39103) ≡ 779571253461654703954552323419603536743112800699800295342759796020674083793976847965525438181277359885244644979928454390200653641941888118974217181671127866802121665129076715318116251139487241000585819283814573881136235731324700312814139908979316320522615942663098416578679265658336226928709796692543813832674498649868176638163712045001375930133088276544525929170190789405362294529021756698361835296319325311289944318068005589692660003695785350340289661223608691896885505420162878541012852366240638387764450832321659308011173840560182901293626625841432287750830001172752870125767495187586966054680993193319888935111712790 [MOD P] := by
    rw [show (P-1)/39103 = 8^682*4 by decide, pow_mul]
    exact (key.pow 4).trans (by decide +kernel)
  apply lucas_primality _ ((3:ℕ) : ZMod P)
  · rw [toField h, Nat.cast_one]
  intro r hr hd
  rw [eq] at hd
  rcases hr.dvd_mul.mp hd with ha | hb
  · rw [(Nat.prime_dvd_prime_iff_eq hr multiplierPrime).mp ha, toField hc]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hb), toField h₂]
    decide +kernel

theorem commonBase : (39103:ℕ)^((P-1)/(2*4096)) ≡ P-1 [MOD P] := by
  have key : (39103:ℕ)^(8^678) ≡ 585285613294664481056538982304469326992851595434029766097912491526643665408170643901188109734420647883768133274699138756217040130458822409859878955933995188367124654924870212676081721977525755475330926814387503158303244179787329746790747609827225698705516657029620420344295526160163452156029768938646921126842536957610415428609350078400987998198196860172678408345654925743312960999784629789983288930446828017011753097808929608776227849009284221641665635674663092594146357092024654629174580467688437173601617590386068323117477504046682439678474897357760023740549418793736731786751573440147464560154969703678009247653049282 [MOD P] :=
    (blocks_correct 39103 678).trans (by decide +kernel)
  rw [show (P-1)/(2*4096) = 8^678*78206 by decide, pow_mul]
  exact (key.pow 78206).trans ((residueStep_correct _ _ (k := 17)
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
    ((P-1)*39103^(4096-1))^((P-1)/(2*4096)) ≡ P-1 [MOD P] := by
  have h : (P-1)^2 ≡ 1 [MOD P] := by decide +kernel
  exact (factorCharacter (4096-1) h (by decide) commonBase).trans (oddSign (4096-1) h ⟨2047,rfl⟩)

theorem previousCharacter :
    ((P-1)*39103^2047)^((P-1)/4096) ≡ 1 [MOD P] := by
  have h : (P-1)^2 ≡ 1 [MOD P] := by decide +kernel
  rw [show (P-1)/4096 = (P-1)/(2*4096)*2 by decide, pow_mul]
  exact (((factorCharacter 2047 h (by decide) commonBase).trans (oddSign 2047 h ⟨1023,rfl⟩)).pow 2).trans h

#print axioms oddSign
#print axioms blocks_correct
#print axioms commonBase
#print axioms factorCharacter
theorem descentData : Certificate P 1 39103 4096 := by
  have hf : (P*1).primeFactorsList = [P] := by
    rw [mul_one, Nat.primeFactorsList_prime lucasThree]
  constructor
  · rw [mul_one]
    exact (Nat.prime_iff.mp lucasThree).squarefree
  · exact (Nat.prime_iff.mp multiplierPrime).squarefree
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
    P * x ^ (8192*r) - y ^ (8192*s) ≠ 39103 * z ^ (4096*k) := by
  simpa using allMultipliers descentData (by decide) (by exact ⟨2048,rfl⟩)
    r s k (y := y) hx hz

theorem oddReduction {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ≠ 0 ∧ (P : ZMod p) - 1 = 39103 * z^4096 := by
  obtain ⟨z,hz⟩ := allTwoPowerOddResidue 12 (by decide) hp
  change z^4096 = 2^(2048:ℕ) at hz
  refine ⟨z, ?_, ?_⟩
  · have h₂ : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    intro h
    rw [h,zero_pow (by decide : 4096 ≠ 0)] at hz
    exact pow_ne_zero _ h₂ hz.symm
  · rw [hz, show P = 39103*2^2048+1 by decide]
    push_cast
    ring

theorem strongLiftInput : (P : ℤ) - 39103*2^4096 ≡ 1 [ZMOD (2:ℤ)^27] ∧
    (4095:ℕ)^2 = 16769025 ∧ 4*16769025^2 = (1124800797802500:ℕ) := by decide +kernel

#print axioms lucasThree
#print axioms topCharacter
#print axioms previousCharacter
#print axioms descentData
#print axioms rationalExclusion
#print axioms oddReduction
#print axioms strongLiftInput
end DyadicAltitude8192
