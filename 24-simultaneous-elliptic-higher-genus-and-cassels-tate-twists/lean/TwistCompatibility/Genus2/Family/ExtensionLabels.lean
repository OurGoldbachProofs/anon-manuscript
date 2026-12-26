import TwistCompatibility.Genus2.Family.ExtensionCurve
import TwistCompatibility.Genus2.Family.PrimeCensus

namespace TwistCompatibility.Genus2.Curves.CurveF.Triple

/-- One signed prime for every address, with the sign in the low bit. -/
def samples : List ℤ := [
  2713,-167,379,-461,541,-587,1087,-881,617,-199,659,-13,149,-139,71,-73,
  97,-23,283,-29,157,-11,103,-137,521,-127,59,-757,101,-43,479,-673,
  337,-311,331,-5,37,-227,79,-41,401,-607,347,-349,53,-19,239,-577,
  241,-359,523,-317,61,-107,271,-113,17,-751,83,-109,269,-67,383,-193,
  193,-383,67,-269,109,-83,751,-17,113,-271,107,-61,317,-523,359,-241,
  577,-239,19,-53,349,-347,607,-401,41,-79,227,-37,5,-331,311,-337,
  673,-479,43,-101,757,-59,127,-521,137,-103,11,-157,29,-283,23,-97,
  73,-71,139,-149,13,-659,199,-617,881,-1087,587,-541,461,-379,167,-2713]

def code (d : ℤ) := SignedPrimes.code 7 31 d + 64 * unitCode 47 d

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def trial (p : ℕ) : Bool :=
  2 ≤ p && p < 53^2 &&
  (List.range 53).all fun m => m < 2 || p ≤ m || p % m != 0

theorem trial_prime {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1,?_⟩
  intro m hm hl hd
  obtain h1 | h1 := h.2 m (List.mem_range.mpr (hl.trans_lt (Nat.sqrt_lt'.mpr h.1.2)))
  · have ht := Nat.sqrt_lt_self h.1.1
    omega
  exact h1 (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem certified :
    (samples.all fun d => trial d.natAbs && decide (d.natAbs ∉ 2 :: curve.old)) = true ∧
    samples.map code = List.range 128 := by
  constructor <;> decide +kernel

theorem sample_prime (d : ℤ) (hd : d ∈ samples) :
    d.natAbs.Prime ∧ d.natAbs ∉ 2 :: curve.old := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certified.1 d hd)
  exact ⟨trial_prime h.1,of_decide_eq_true h.2⟩

end TwistCompatibility.Genus2.Curves.CurveF.Triple
