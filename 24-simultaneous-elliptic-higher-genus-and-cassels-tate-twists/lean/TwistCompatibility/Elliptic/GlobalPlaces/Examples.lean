import TwistCompatibility.Elliptic.GlobalPlaces.Certificate
import TwistCompatibility.Elliptic.Boundary.EqSharp

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def layers (p : ℕ) : List ℤ := if p = 2 then [1,3,5,7] else [1,nonsquare p]

def badOdd (c : Curve) : Finset ℕ :=
  (c.H.natAbs.primeFactors ∪ c.K.natAbs.primeFactors ∪
    (c.H-c.K).natAbs.primeFactors).erase 2

theorem exact_support : ∀ c ∈ examples, c.ps.toFinset = badOdd c ∧
    ∀ p ∈ c.ps, p.Prime ∧ p ≠ 2 ∧ sc p (nonsquare p) = 1 := by decide +kernel

theorem distinct_examples : ∀ c ∈ examples, c.H ≠ 0 ∧ c.K ≠ 0 ∧ c.H ≠ c.K := by decide

/-- Each numerator x stands for x/4 on the indicated twist. The omitted
zero word is given by the point at infinity. -/
def numerators (H : ℤ) (p : ℕ) (u : ℤ) : List ℤ :=
  if H = 16 ∧ p = 2 ∧ u = 1 then [12, 72, 24, 384, 512, 704, 3648] else
  if H = 16 ∧ p = 2 ∧ u = 3 then [28, 40, 88, 320, 512, 896, 3776] else
  if H = 16 ∧ p = 2 ∧ u = 5 then [44, 56, 384, 104, 512, 960, 3904] else
  if H = 16 ∧ p = 2 ∧ u = 7 then [60, 456, 512, 120, 896, 576, 4032] else
  if H = 16 ∧ p = 7 ∧ u = 1 then [1, 67, 71] else
  if H = 16 ∧ p = 7 ∧ u = 3 then [1, 31, 206] else
  if H = -64 ∧ p = 2 ∧ u = 1 then [-4, 8, 56, 256, 3584, 2048, 14080] else
  if H = -64 ∧ p = 2 ∧ u = 3 then [-20, 40, -8, 1792, 1536, 2048, 13568] else
  if H = -64 ∧ p = 2 ∧ u = 5 then [-36, 24, -24, -512, -768, 2048, 13056] else
  if H = -64 ∧ p = 2 ∧ u = 7 then [-52, 8, -40, 768, 1536, 2048, 12544] else
  if H = -64 ∧ p = 31 ∧ u = 1 then [4, -225, 116] else
  if H = -64 ∧ p = 31 ∧ u = 3 then [2, 7, 69] else
  if H = 130 ∧ p = 2 ∧ u = 1 then [21, 4, 32, 40, 468, 640, 1160] else
  if H = 130 ∧ p = 2 ∧ u = 3 then [61, 1580, 1568, 24, 56, 508, 640] else
  if H = 130 ∧ p = 2 ∧ u = 5 then [101, 212, 32, 2632, 548, 640, 3240] else
  if H = 130 ∧ p = 2 ∧ u = 7 then [141, 3660, 252, 32, 3672, 640, 4280] else
  if H = 130 ∧ p = 5 ∧ u = 1 then [525, 645, 1145] else
  if H = 130 ∧ p = 5 ∧ u = 2 then [25, 415, 665] else
  if H = 130 ∧ p = 13 ∧ u = 1 then [21, 26, 546] else
  if H = 130 ∧ p = 13 ∧ u = 2 then [41, 13, 1105] else
  if H = 27588 ∧ p = 2 ∧ u = 1 then [110364, 15072, 15096, 112, 15496, 128, 110480] else
  if H = 27588 ∧ p = 2 ∧ u = 3 then [12, 8, 45152, 24, 45184, 16, 331184] else
  if H = 27588 ∧ p = 2 ∧ u = 5 then [551772, 24, 551856, 224, 75688, 128, 551888] else
  if H = 27588 ∧ p = 2 ∧ u = 7 then [12, 40, 80, 96, 105784, 128, 772592] else
  if H = 27588 ∧ p = 3 ∧ u = 1 then [15051, 110358, 15093] else
  if H = 27588 ∧ p = 3 ∧ u = 2 then [15, 18, 30132] else
  if H = 27588 ∧ p = 11 ∧ u = 1 then [110473, 15169, 111683] else
  if H = 27588 ∧ p = 11 ∧ u = 2 then [88, 222035, 2662] else
  if H = 27588 ∧ p = 19 ∧ u = 1 then [15162, 21907, 124070] else
  if H = 27588 ∧ p = 19 ∧ u = 2 then [220932, 222148, 234422] else
  []

theorem point_certificates : ∀ c ∈ examples, ∀ p ∈ 2 :: c.ps, ∀ u ∈ layers p,
    verified p (u*c.H) (u*c.K) (numerators c.H p u) = true := by decide +kernel

theorem layer_ne : ∀ c ∈ examples, ∀ p ∈ 2 :: c.ps, ∀ u ∈ layers p, u ≠ 0 := by decide

theorem distinct_twist {c : Curve} (hc : c ∈ examples) {u : ℤ} (hu : u ≠ 0) :
    Distinct (u*c.H) (u*c.K) := by
  obtain ⟨h,k,d⟩ := distinct_examples c hc
  exact ⟨mul_ne_zero hu h,mul_ne_zero hu k,fun e => d (mul_left_cancel₀ hu e)⟩

theorem exact_layers {c : Curve} (hc : c ∈ examples) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ 2 :: c.ps) {u : ℤ} (hu : u ∈ layers p) (z : ℕ) :
    z ∈ localImage p (u*c.H) (u*c.K) ↔ allowed p (u*c.H) (u*c.K) z = true :=
  verified_iff (distinct_twist hc (layer_ne c hc p hp u hu)) (point_certificates c hc p hp u hu) z

end TwistCompatibility.Elliptic.GlobalPlaces
