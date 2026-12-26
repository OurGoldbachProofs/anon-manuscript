import TwistCompatibility.Elliptic.GlobalPlaces.Products

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

variable {p : ℕ} [Fact p.Prime] {x : Pair} {h k d : ℤ}

/-- Membership at every completion, without numerical support restrictions. -/
def Everywhere (h k : ℤ) (x : Pair) : Prop :=
  signPair x ∈ Set.range (realMap h k) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], localPair p x ∈ localImage p h k

def Units (p : ℕ) (x : Pair) := (x.1 : ZMod p) ≠ 0 ∧ (x.2 : ZMod p) ≠ 0

def Separated (p : ℕ) (h k : ℤ) : Prop :=
  (h : ZMod p) ≠ 0 ∧ (k : ZMod p) ≠ 0 ∧ ((↑(h-k : ℤ)) : ZMod p) ≠ 0

theorem norm_unit {a : ℤ} (ha : (a : ZMod p) ≠ 0) : ‖(a : ℚ_[p])‖ = 1 := by
  simpa only [PadicInt.coe_intCast] using Odd.unit_norm (x := (a : ℤ_[p]))
    (by rwa [map_intCast])

theorem separated_good (hs : Separated p h k) : Odd.Good (h : ℚ_[p]) k :=
  ⟨norm_unit hs.1,norm_unit hs.2.1,by rw [← Int.cast_sub]; exact norm_unit hs.2.2⟩

theorem separated_twist (hs : Separated p h k) (hd : (d : ZMod p) ≠ 0) :
    Separated p (d*h) (d*k) := by
  simp only [Separated,← mul_sub,Int.cast_mul]
  exact ⟨mul_ne_zero hd hs.1,mul_ne_zero hd hs.2.1,mul_ne_zero hd hs.2.2⟩

theorem good_units (hp : p ≠ 2) (hs : Separated p h k) (hx : Units p x) :
    localPair p x ∈ localImage p h k := by
  have hh := separated_good hs
  rw [localImage,ite_eq_right hp,localPair_odd hp,cl_unit_int hx.1,cl_unit_int hx.2]
  let a : Odd.Class := (0,Redei.symbol x.1 p)
  let b : Odd.Class := (0,Redei.symbol x.2 p)
  obtain ⟨P,hP⟩ := (Odd.good_image (a := a) (b := b) (c := a+b) hp hh).mpr
    ⟨Odd.twice _,rfl,rfl,rfl⟩
  exact ⟨P,by rw [packedOdd,hP]⟩

theorem unit_character (hp : p ≠ 2) {a b : ℤ} (ha : (a : ZMod p) ≠ 0) :
    atOdd p a b = Redei.symbol a p * (Odd.cl (b : ℚ_[p])).1 := by
  rw [atOdd_eq hp,cl_unit_int ha]
  simp [Odd.symbol]

theorem signed_prime_parity (hd : d.natAbs = p) :
    (Odd.cl (d : ℚ_[p])).1 = 1 := by
  rcases Int.natAbs_eq d with e|e
  · rw [hd] at e
    rw [e,Int.cast_natCast,Odd.cl_prime]
  rw [hd] at e
  rw [e,Int.cast_neg,Int.cast_natCast,Odd.cl_neg Odd.prime_ne,Odd.mn,
    Odd.cl_prime,Prod.fst_add,zero_add]

theorem simple_valuation (hd : d.natAbs = p) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (Odd.cl ((↑(d*a : ℤ)) : ℚ_[p])).1 = 1 := by
  have hd' : (d : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (by
    have := (Fact.out : p.Prime).ne_zero
    omega)
  have ha' : (a : ℚ_[p]) ≠ 0 := Odd.nonzero_norm (norm_unit ha)
  rw [Int.cast_mul,Odd.cl_mul hd' ha',Prod.fst_add,signed_prime_parity hd,cl_unit_int ha,
    add_zero]

theorem even_product {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : (Odd.cl (a : ℚ_[p])).1 = 1) (hv : (Odd.cl (b : ℚ_[p])).1 = 1) :
    (Odd.cl ((↑(a*b : ℤ)) : ℚ_[p])).1 = 0 := by
  rw [Int.cast_mul,Odd.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb),Prod.fst_add,
    hu,hv,CharTwo.add_self_eq_zero]

/-- On a simple ramified twist, orthogonality to the two rational branch points
forces the two unramified entries to split. -/
theorem force_trivial (hp : p ≠ 2) (s : Distinct h k) (hx : Units p x)
    (hh : (Odd.cl (h : ℚ_[p])).1 = 1) (hk : (Odd.cl (k : ℚ_[p])).1 = 1)
    (hd : (Odd.cl ((↑(h-k : ℤ)) : ℚ_[p])).1 = 1)
    (hz : oddPairing p x (torsionZero h k) = 0)
    (hl : oddPairing p x (torsionLeft h k) = 0) : localPair p x = 0 := by
  have hn : (Odd.cl ((↑(-h : ℤ)) : ℚ_[p])).1 = 1 := by
    rw [Int.cast_neg,Odd.cl_neg (s.cast p).left,Odd.mn,Prod.fst_add,zero_add,hh]
  simp only [oddPairing,torsionZero,torsionLeft,unit_character hp hx.1,unit_character hp hx.2,
    hn,even_product s.left s.right hh hk,even_product s.left (sub_ne_zero.mpr s.apart) hh hd,
    hh,mul_zero,mul_one,add_zero,zero_add] at hz hl
  rw [localPair_odd hp,cl_unit_int hx.1,cl_unit_int hx.2,hz,hl]
  rfl

theorem force_pair (p : ℕ) (s : Distinct h k) (hx : Regular x) {y : Pair} (hy : Regular y)
    (hr : signPair x ∈ Set.range (realMap h k)) (hr' : signPair y ∈ Set.range (realMap h k))
    (ht : localPair 2 x ∈ localImage 2 h k)
    (ho : ∀ q : ℕ, ∀ [Fact q.Prime], q ≠ 2 → q ≠ p → localPair q x ∈ localImage q h k)
    (hall : ∀ q : ℕ, ∀ [Fact q.Prime], localPair q y ∈ localImage q h k) :
    oddPairing p x y = 0 := by
  apply missing_odd p hx hy (real_pairing_zero s hr hr') (two_pairing_zero s ht (hall 2))
  intro q hq hq' hn
  let : Fact q.Prime := ⟨hq⟩
  exact odd_pairing_zero hq' s (ho q hq' hn) (hall q)

/-- A single omitted ramified place can be restored from reciprocity. -/
theorem restore (hp : p ≠ 2) (hs : Separated p h k) (s : Distinct (d*h) (d*k))
    (hd : d.natAbs = p) (hx : Regular x) (hu : Units p x)
    (hr : signPair x ∈ Set.range (realMap (d*h) (d*k)))
    (ht : localPair 2 x ∈ localImage 2 (d*h) (d*k))
    (ho : ∀ q : ℕ, ∀ [Fact q.Prime], q ≠ 2 → q ≠ p →
      localPair q x ∈ localImage q (d*h) (d*k)) :
    Everywhere (d*h) (d*k) x ∧ localPair p x = 0 := by
  have e := force_trivial hp s hu (simple_valuation hd hs.1) (simple_valuation hd hs.2.1)
    (by rw [← mul_sub]; exact simple_valuation hd hs.2.2)
    (force_pair p s hx (torsion_regular s).1 hr (real_torsion s).1 ht ho
      (fun q _ => (finite_torsion s q).1))
    (force_pair p s hx (torsion_regular s).2 hr (real_torsion s).2 ht ho
      (fun q _ => (finite_torsion s q).2))
  refine ⟨⟨hr,?_⟩,e⟩
  intro q _
  by_cases hq : q = 2
  · subst q
    exact ht
  by_cases hn : q = p
  · subst q
    rw [e]
    exact zero_image _ _ _
  exact ho q hq hn

end TwistCompatibility.Elliptic.GlobalPlaces
