import CondensedZenith.LowerRows

/-! The integral edge update with a gcd reduction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def commonFactor (r : Ray) :=
  Nat.gcd (r.top 0) (Nat.gcd (r.top 1) (Nat.gcd (r.top 2) (Nat.gcd (r.top 3) r.bot)))
def shorten (r : Ray) : Ray :=
  ⟨fun i => r.top i / commonFactor r,r.bot / commonFactor r⟩
def mix (a b : ℤ) (m n : ℕ) := (a * (n:ℤ) - b * (m:ℤ)).toNat
def rawMeet (p : Row) (x y : Ray) : Ray :=
  ⟨fun i => mix (p.value x) (p.value y) (x.top i) (y.top i),
    mix (p.value x) (p.value y) x.bot y.bot⟩
def meet (p : Row) (x y : Ray) := shorten (rawMeet p x y)

lemma factors (r : Ray) :
    (∀ i, commonFactor r ∣ r.top i) ∧ commonFactor r ∣ r.bot := by
  let t := Nat.gcd (r.top 3) r.bot
  let u := Nat.gcd (r.top 2) t
  let v := Nat.gcd (r.top 1) u
  have ha : commonFactor r ∣ v := Nat.gcd_dvd_right _ _
  have hb : commonFactor r ∣ u := ha.trans (Nat.gcd_dvd_right _ _)
  have hc : commonFactor r ∣ t := hb.trans (Nat.gcd_dvd_right _ _)
  refine ⟨?_,hc.trans (Nat.gcd_dvd_right _ _)⟩
  intro i
  fin_cases i
  · exact Nat.gcd_dvd_left _ _
  · exact ha.trans (Nat.gcd_dvd_left _ _)
  · exact hb.trans (Nat.gcd_dvd_left _ _)
  exact hc.trans (Nat.gcd_dvd_left _ _)

lemma mixEq {a b : ℤ} (ha : 0 < a) (hb : b < 0) (m n : ℕ) :
    (mix a b m n : ℤ) = a * (n:ℤ) - b * (m:ℤ) := by
  exact Int.toNat_of_nonneg (sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)).trans
      (mul_nonneg ha.le (by positivity))))

variable {p : Row} {x y : Ray}

lemma reducedSpec (ha : 0 < p.value x) (hb : p.value y < 0) :
    reducedMeet x y (meet p x y) (p.value x) (p.value y)
      (commonFactor (rawMeet p x y)) := by
  let r := rawMeet p x y
  have hc (n : ℕ) (h : commonFactor r ∣ n) :
      (commonFactor r:ℤ) * ((n / commonFactor r : ℕ):ℤ) = n := by
    exact_mod_cast Nat.mul_div_cancel' h
  constructor
  · intro i
    exact (hc (r.top i) ((factors r).1 i)).trans (mixEq ha hb _ _)
  exact (hc r.bot (factors r).2).trans (mixEq ha hb _ _)

theorem meetSpec (hx : 0 < x.top 0) (hy : 0 < y.top 0)
    (ha : 0 < p.value x) (hb : p.value y < 0) :
    0 < (meet p x y).top 0 ∧
      (meet p x y).norm = crossingPoint p.plane x.norm y.norm := by
  have hz : (0:ℤ) < (rawMeet p x y).top 0 := by
    unfold rawMeet
    dsimp only
    rw [mixEq ha hb]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hb (by exact_mod_cast hx)).trans
      (mul_pos ha (by exact_mod_cast hy)))
  have hg : 0 < commonFactor (rawMeet p x y) :=
    Nat.pos_of_dvd_of_pos ((factors _).1 0) (by exact_mod_cast hz)
  exact integerCross (reducedSpec ha hb) hx hy ha hb (by exact_mod_cast hg)
    scalePos (rowValue p hx) (rowValue p hy)

end CondensedZenith.Anisotropic
