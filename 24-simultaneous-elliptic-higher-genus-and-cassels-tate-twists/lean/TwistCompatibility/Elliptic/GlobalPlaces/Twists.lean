import TwistCompatibility.Elliptic.GlobalPlaces.Examples

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

variable {p : ℕ} [Fact p.Prime] {c : Curve} {d u : ℤ}

theorem scale_odd {h k t : ℚ_[p]} (ht : t ≠ 0) {a b c : Odd.Class}
    (m : Odd.Hit h k a b c) : Odd.Hit (t^2*h) (t^2*k) a b c := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,tr,hx,hh,hk⟩
  · exact Odd.zero_hit _ _
  have h {z : ℚ_[p]} (hz : z ≠ 0) : Odd.cl (t^2*z) = Odd.cl z := by
    rw [Odd.cl_mul (pow_ne_zero 2 ht) hz,Odd.cl_square (pow_ne_zero 2 ht) (IsSquare.sq _),
      zero_add]
  refine Or.inr ⟨t^2*x,tr,?_,?_,?_⟩
  · intro he
    rw [h (right_ne_zero_of_mul he)]
    exact hx (right_ne_zero_of_mul he)
  · intro he
    have hn := mt (congrArg (t^2 * ·)) he
    rw [← mul_sub,h (sub_ne_zero.mpr hn)]
    exact hh hn
  intro he
  have hn := mt (congrArg (t^2 * ·)) he
  rw [← mul_sub,h (sub_ne_zero.mpr hn)]
  exact hk hn

theorem scale_odd_iff {h k t : ℚ_[p]} (ht : t ≠ 0) {a b c : Odd.Class} :
    Odd.Hit h k a b c ↔ Odd.Hit (t^2*h) (t^2*k) a b c := by
  refine ⟨scale_odd ht,fun m => ?_⟩
  have h₀ := scale_odd (inv_ne_zero ht) m
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ht),inv_mul_cancel_left₀ (pow_ne_zero _ ht)] at h₀

theorem same_image (hc : c ∈ examples) (hd : d ≠ 0) (hu : u ≠ 0)
    (he : reading p d = reading p u) :
    localImage p (d*c.H) (d*c.K) = localImage p (u*c.H) (u*c.K) := by
  ext z
  rw [finite_iff (distinct_twist hc hd),finite_iff (distinct_twist hc hu)]
  by_cases hp : p = 2
  · subst p
    simp only [reading,↓reduceIte] at he
    obtain ⟨t,ht,he'⟩ := (DyadicPadic.same_class
      (Int.cast_ne_zero.mpr hd) (Int.cast_ne_zero.mpr hu)).mp (DyadicPadic.code_inj he)
    simp only [criterion,↓reduceIte,Int.cast_mul,he',mul_comm (u : ℚ_[2]) (t^2),mul_assoc,
      ← DyadicPadic.scale_iff ht]
  simp only [reading,hp,↓reduceIte] at he
  obtain ⟨t,ht,he'⟩ := (Odd.same_class hp
    (Int.cast_ne_zero.mpr hd) (Int.cast_ne_zero.mpr hu)).mp (oddCode_inj he)
  simp only [criterion,hp,↓reduceIte,Int.cast_mul,he',mul_comm (u : ℚ_[p]) (t^2),mul_assoc,
    ← scale_odd_iff ht]

def twoLayer (l : ℕ) : ℤ := 2*(l%4)+1

def oddLayer (c : Curve) (p z : ℕ) : ℤ :=
  if z.testBit (c.ps.idxOf p) then nonsquare p else 1

theorem two_layer_mem (l : ℕ) : twoLayer l ∈ layers 2 := by
  simp [layers,twoLayer]
  omega

theorem odd_layer_mem (c : Curve) (p z : ℕ) (hp : p ≠ 2) : oddLayer c p z ∈ layers p := by
  simp [layers,oddLayer,hp]
  cases z.testBit (c.ps.idxOf p) <;> simp

theorem two_layer (hd : unitInput c d) :
    reading 2 d = reading 2 (twoLayer (actualLabel d)) := by
  have hh := hd.1
  have hr : twoLayer (actualLabel d) = d%8 := by
    unfold twoLayer actualLabel
    split <;> omega
  rw [hr,two_unit_reading (by omega),two_unit_reading (by omega)]
  simp [unit]

theorem odd_layer (hc : c ∈ examples) (hd : unitInput c d) (hp : p ∈ c.ps) :
    reading p d = reading p (oddLayer c p (word d c.ps)) := by
  obtain ⟨_,ho,hg⟩ := hd.2 p hp
  have ht := (exact_support c hc).2 p hp
  have hm := sc_sound (p := p) (x := nonsquare p) (by rw [ht.2.2]; simp [radix,ho])
  rw [ht.2.2] at hm
  have hv : (d : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast] at hg
    intro he
    have h := Nat.dvd_gcd he (dvd_refl p)
    rw [hg] at h
    exact (Fact.out : p.Prime).not_dvd_one h
  have hi := List.idxOf_lt_length_iff.mpr hp
  have hw := word_bit d c.ps _ hi
  rw [List.getElem_idxOf hi] at hw
  have h1 : reading p 1 = 0 := by
    simp only [reading,ho,↓reduceIte,Int.cast_one,Odd.cl_square one_ne_zero IsSquare.one]
    rfl
  rw [oddLayer,hw]
  have hr : reading p d = oddCode (0,Redei.symbol d p) := by
    simp [reading,ho,cl_unit_int hv]
  rcases jacobiSym.eq_one_or_neg_one hg with h|h <;>
    norm_num [hr,Redei.symbol,h,hm.2,h1] <;> rfl

theorem unit_ne (hd : unitInput c d) : d ≠ 0 := by
  have := hd.1
  omega

theorem actual_two (hc : c ∈ examples) (hd : unitInput c d) (z : ℕ) :
    z ∈ localImage 2 (d*c.H) (d*c.K) ↔
      allowed 2 (twoLayer (actualLabel d)*c.H) (twoLayer (actualLabel d)*c.K) z = true := by
  have h := two_layer_mem (actualLabel d)
  rw [same_image hc (unit_ne hd) (layer_ne c hc 2 List.mem_cons_self _ h) (two_layer hd)]
  exact exact_layers hc List.mem_cons_self h z

theorem actual_odd (hc : c ∈ examples) (hd : unitInput c d) (hp : p ∈ c.ps) (z : ℕ) :
    z ∈ localImage p (d*c.H) (d*c.K) ↔
      allowed p (oddLayer c p (word d c.ps)*c.H) (oddLayer c p (word d c.ps)*c.K) z = true := by
  have h := odd_layer_mem c p (word d c.ps) (hd.2 p hp).2.1
  have ht := List.mem_cons_of_mem 2 hp
  rw [same_image hc (unit_ne hd) (layer_ne c hc p ht _ h) (odd_layer hc hd hp)]
  exact exact_layers hc ht h z

end TwistCompatibility.Elliptic.GlobalPlaces
