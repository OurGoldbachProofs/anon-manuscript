import TwistCompatibility.Elliptic.GlobalPlaces.Rows

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

variable {p q : ℕ} [Fact p.Prime] {x y : Pair} {h k : ℤ}

def oddPairing (p : ℕ) (x y : Pair) := atOdd p x.1 y.2 + atOdd p x.2 y.1

def twoPairing (x y : Pair) := atTwo x.1 y.2 + atTwo x.2 y.1

def realPairing (x y : Pair) := signBit x.1 * signBit y.2 + signBit x.2 * signBit y.1

theorem odd_pairing_eq (hp : p ≠ 2) (x y : Pair) :
    (oddPairing p x y).val = cross p (localPair p x) (localPair p y) := by
  rw [localPair_odd hp,localPair_odd hp,odd_cross hp,oddPairing,atOdd_eq hp,atOdd_eq hp]
  have he (e : F) (a b f g : Odd.Class) : Odd.symbol e a g + Odd.symbol e b f =
      Restoration.hilbert e (Odd.columns a b) (Odd.columns f g) := by
    simp [Odd.columns,Odd.symbol,Restoration.hilbert,Upstream.Graph.pair]
    ring
  rw [he]

theorem odd_pairing_zero (hp : p ≠ 2) (s : Distinct h k) (hx : localPair p x ∈ localImage p h k)
    (hy : localPair p y ∈ localImage p h k) : oddPairing p x y = 0 := by
  rw [← ZMod.val_eq_zero,odd_pairing_eq hp,image_orthogonal s hx hy]

theorem two_pairing_zero (s : Distinct h k) (hx : localPair 2 x ∈ localImage 2 h k)
    (hy : localPair 2 y ∈ localImage 2 h k) : twoPairing x y = 0 := by
  rw [← ZMod.val_eq_zero]
  have he := image_orthogonal s hx hy
  rw [localPair_two,localPair_two,two_cross] at he
  exact he

theorem real_pairing_zero (s : Distinct h k) (hx : signPair x ∈ Set.range (realMap h k))
    (hy : signPair y ∈ Set.range (realMap h k)) : realPairing x y = 0 := by
  rw [signPair,real_iff s] at hx hy
  have ht (r : ℕ) (a b g j : F) (ha : realTest r a b = 0) (hb : realTest r g j = 0) :
      a*j+b*g = 0 := by
    unfold realTest at ha hb
    split_ifs at ha hb
    · simp [ha,hb]
    · simp [ha,hb]
    revert a b g j
    decide
  exact ht _ _ _ _ _ hx hy

theorem cover_abs {a : ℤ} (ha : a ≠ 0) {S : Finset ℕ} (h : a.natAbs.primeFactors ⊆ S) :
    Covers S a := fun p hp _ hd => h (hp.mem_primeFactors hd (by omega))

/-- The cross symbol at the omitted odd prime is determined by the other places. -/
theorem missing_odd (q : ℕ) (hx : Regular x) (hy : Regular y) (hr : realPairing x y = 0)
    (ht : twoPairing x y = 0)
    (ho : ∀ p, p.Prime → p ≠ 2 → p ≠ q → oddPairing p x y = 0) :
    oddPairing q x y = 0 := by
  let S := insert q (x.1.natAbs.primeFactors ∪ x.2.natAbs.primeFactors ∪
    y.1.natAbs.primeFactors ∪ y.2.natAbs.primeFactors)
  have hx₁ : Covers S x.1 := cover_abs hx.1 (by intro i hi; simp [S,hi])
  have hx₂ : Covers S x.2 := cover_abs hx.2 (by intro i hi; simp [S,hi])
  have hy₁ : Covers S y.1 := cover_abs hy.1 (by intro i hi; simp [S,hi])
  have hy₂ : Covers S y.2 := cover_abs hy.2 (by intro i hi; simp [S,hi])
  have he : realPairing x y + twoPairing x y + ∑ p ∈ S, oddPairing p x y = 0 := by
    rw [show realPairing x y + twoPairing x y + ∑ p ∈ S, oddPairing p x y =
        total S x.1 y.2 + total S x.2 y.1 by
      simp only [total,realPairing,twoPairing,oddPairing,Finset.sum_add_distrib]; abel,
      reciprocity hx.1 hy.2 hx₁ hy₂,reciprocity hx.2 hy.1 hx₂ hy₁,zero_add]
  have hh (p : ℕ) (_ : p ∈ S) (hp : p ≠ q) : oddPairing p x y = 0 := by
    by_cases h : p.Prime ∧ p ≠ 2
    · exact ho p h.1 h.2 hp
    rw [oddPairing,atOdd,atOdd,dite_eq_right h,dite_eq_right h,zero_add]
  rwa [hr,ht,zero_add,zero_add,Finset.sum_eq_single_of_mem q (Finset.mem_insert_self _ _) hh] at he

def torsionZero (h k : ℤ) : Pair := (h*k,-h)

def torsionLeft (h k : ℤ) : Pair := (h,h*(h-k))

theorem torsion_regular (s : Distinct h k) :
    Regular (torsionZero h k) ∧ Regular (torsionLeft h k) :=
  ⟨⟨mul_ne_zero s.left s.right,neg_ne_zero.mpr s.left⟩,
    ⟨s.left,mul_ne_zero s.left (sub_ne_zero.mpr s.apart)⟩⟩

theorem negative_cast (x : ℤ) : negative (x : ℝ) = signBit x := by simp [negative,signBit]

theorem real_torsion (s : Distinct h k) :
    signPair (torsionZero h k) ∈ Set.range (realMap h k) ∧
    signPair (torsionLeft h k) ∈ Set.range (realMap h k) := by
  have he : (h:ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.left
  constructor
  · refine ⟨some ⟨(0,0),by simp⟩,?_⟩
    simp only [realMap,coordinates,signPair,torsionZero,Ne.symm he,↓reduceIte,zero_sub,
      ← Int.cast_neg,negative_cast]
    rw [← sign_mul (neg_ne_zero.mpr s.left) (neg_ne_zero.mpr s.right),neg_mul_neg]
  refine ⟨some ⟨(h,0),by simp⟩,?_⟩
  simp only [realMap,coordinates,signPair,torsionLeft,he,↓reduceIte,← Int.cast_sub,
    negative_cast,sign_mul s.left (sub_ne_zero.mpr s.apart)]

theorem finite_torsion (s : Distinct h k) (p : ℕ) [Fact p.Prime] :
    localPair p (torsionZero h k) ∈ localImage p h k ∧
    localPair p (torsionLeft h k) ∈ localImage p h k := by
  rw [finite_iff s,finite_iff s]
  by_cases hp : p = 2
  · subst p
    have hh := (s.cast 2).left
    have hd := sub_ne_zero.mpr (s.cast 2).apart
    have hz := DyadicPadic.root_zero h k
    have hl := DyadicPadic.root_left h k
    rw [DyadicPadic.root_product (s.cast 2)] at hz
    simp only [criterion,↓reduceIte,localPair_two,torsionZero,torsionLeft,Int.cast_neg,
      Int.cast_mul,Int.cast_sub,DyadicPadic.cl_mul hh hd]
    exact ⟨⟨_,_,by rwa [← DyadicPadic.third (DyadicPadic.trace_zero hz)],rfl⟩,
      ⟨_,_,by rwa [← DyadicPadic.third (DyadicPadic.trace_zero hl)],rfl⟩⟩
  have hh := (s.cast p).left
  have hd := sub_ne_zero.mpr (s.cast p).apart
  have hz := Odd.root_zero (h : ℚ_[p]) k
  have hl := Odd.root_left (h : ℚ_[p]) k
  rw [Odd.root_product (s.cast p)] at hz
  simp only [criterion,hp,↓reduceIte,localPair_odd hp,torsionZero,torsionLeft,Int.cast_neg,
    Int.cast_mul,Int.cast_sub,Odd.cl_mul hh hd]
  exact ⟨⟨_,_,by rwa [← Odd.last_eq (Odd.trace_zero hz)],rfl⟩,
    ⟨_,_,by rwa [← Odd.last_eq (Odd.trace_zero hl)],rfl⟩⟩

end TwistCompatibility.Elliptic.GlobalPlaces
