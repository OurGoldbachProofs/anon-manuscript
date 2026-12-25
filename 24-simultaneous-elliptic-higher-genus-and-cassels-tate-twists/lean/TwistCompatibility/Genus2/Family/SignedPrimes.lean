import TwistCompatibility.Genus2.Family.AddedPlaceProof
import Mathlib.Data.Nat.Squarefree

noncomputable section
namespace TwistCompatibility.Genus2.Curves

namespace SignedPrimes

/-- The three odd primes, in the order in which their bits occur in the table. -/
def signature (a b : ℕ) (d : ℤ) : Key :=
  (CurveH.realIndex d, CurveH.twoIndex d, CurveH.symbol 3 d, CurveH.symbol a d, CurveH.symbol b d)

/-- A prime away from the support can be deleted. At exceptional primes
the unreduced kernel contains the four torsion dimensions. -/
def signed (E : Curve) (l : List Chart) (key : ℤ → Key) (t : ℤ) : ℕ :=
  if t.natAbs ∈ 2 :: E.old then unreduced E l t - 4 else reduced E l (index (key t))

/-- For twists with more than one prime factor, use the full set of equations. -/
def value (E : Curve) (l : List Chart) (key : ℤ → Key) (d : ℤ) : ℕ :=
  let t := CurveH.squarefreePart d
  if t.natAbs.Prime then signed E l key t else AddedPlace.dimension E l t - 4

theorem prime_eq (E : Curve) (l : List Chart) (key : ℤ → Key)
    {d : ℤ} (hp : d.natAbs.Prime) : value E l key d = signed E l key d := by
  have hs := Int.squarefree_natAbs.mp hp.prime.squarefree
  simp [value, CurveH.squarefreePart, hs, hp]

theorem composite_eq (E : Curve) (l : List Chart) (key : ℤ → Key)
    {d : ℤ} (hn : d.natAbs ≠ 0) (hp : ¬ d.natAbs.Prime)
    (hs : d.natAbs.primeFactorsList.Nodup) :
    value E l key d = AddedPlace.dimension E l d - 4 := by
  have hsq := Int.squarefree_natAbs.mp ((Nat.squarefree_iff_nodup_primeFactorsList hn).mpr hs)
  simp [value, CurveH.squarefreePart, hsq, hp]

theorem fresh_value (E : Curve) (l : List Chart) (key : ℤ → Key)
    {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: E.old) :
    value E l key d = reduced E l (index (key d)) := by
  rw [prime_eq _ _ _ hp, signed, ite_eq_right hn]

theorem at_old {E : Curve} {l : List Chart} {t : ℤ} (h : t.natAbs ∈ 2 :: E.old) :
    unreduced E l t - 4 ∈ oldList E l := by
  apply List.mem_flatMap.mpr
  refine ⟨t.natAbs,h,?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases Int.natAbs_eq_iff.mp (show t.natAbs = t.natAbs from rfl) with h | h
  · exact .inl (congrArg (fun x => unreduced E l x - 4) h)
  · exact .inr (congrArg (fun x => unreduced E l x - 4) h)

theorem bound {E : Curve} {l : List Chart} {v exc : List ℕ}
    (h : DescentResult E l v exc) (hs : exc.all (· ≥ 2) = true)
    (key : ℤ → Key) {d : ℤ} (hp : d.natAbs.Prime) : 2 ≤ value E l key d := by
  rw [prime_eq _ _ _ hp, signed]
  split
  · rename_i he
    have hm := at_old (l := l) he
    rw [h.old] at hm
    exact of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  · exact h.minimum.2 ⟨key d, rfl⟩

theorem both {E : Curve} {l : List Chart} {v exc : List ℕ}
    (h : DescentResult E l v exc) (hs : exc.all (· ≥ 2) = true)
    (key : ℤ → Key) (q : ℕ) (hp : q.Prime) :
    2 ≤ value E l key q ∧ 2 ≤ value E l key (-(q : ℤ)) :=
  ⟨bound h hs _ (by simpa), bound h hs _ (by simpa)⟩

end SignedPrimes

namespace CurveD

def newKey := SignedPrimes.signature 23 47
def sAlg := SignedPrimes.value model charts newKey

theorem new_prime_value {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: model.old) :
    sAlg d = reduced model charts (index (newKey d)) :=
  SignedPrimes.fresh_value _ _ _ hp hn

theorem every_prime (q : ℕ) (hp : q.Prime) : 2 ≤ sAlg q ∧ 2 ≤ sAlg (-(q : ℤ)) :=
  SignedPrimes.both descent (by decide) newKey q hp

theorem two_new_primes : sAlg (5*7) = 0 := by
  rw [sAlg,SignedPrimes.composite_eq _ _ _ (by decide) (by decide +kernel) (by decide +kernel),
    AddedPlace.D.2]

end CurveD

namespace CurveF

def newKey := SignedPrimes.signature 7 31
def sAlg := SignedPrimes.value model charts newKey

theorem new_prime_value {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: model.old) :
    sAlg d = reduced model charts (index (newKey d)) :=
  SignedPrimes.fresh_value _ _ _ hp hn

theorem every_prime (q : ℕ) (hp : q.Prime) : 2 ≤ sAlg q ∧ 2 ≤ sAlg (-(q : ℤ)) :=
  SignedPrimes.both descent (by decide) newKey q hp

theorem two_new_primes : sAlg (5*23) = 0 := by
  rw [sAlg,SignedPrimes.composite_eq _ _ _ (by decide) (by decide +kernel) (by decide +kernel),
    AddedPlace.F.2]

end CurveF

namespace CurveG

def newKey := SignedPrimes.signature 23 47
def sAlg := SignedPrimes.value model charts newKey

theorem new_prime_value {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: model.old) :
    sAlg d = reduced model charts (index (newKey d)) :=
  SignedPrimes.fresh_value _ _ _ hp hn

theorem every_prime (q : ℕ) (hp : q.Prime) : 2 ≤ sAlg q ∧ 2 ≤ sAlg (-(q : ℤ)) :=
  SignedPrimes.both descent (by decide) newKey q hp

theorem two_new_primes : sAlg (5*79) = 0 ∧ sAlg (5*13) = 1 := by
  constructor
  · rw [sAlg,SignedPrimes.composite_eq _ _ _ (by decide) (by decide +kernel) (by decide +kernel),
      AddedPlace.G_even.2]
  · rw [sAlg,SignedPrimes.composite_eq _ _ _ (by decide) (by decide +kernel) (by decide +kernel),
      AddedPlace.G_odd.2]

end CurveG

namespace CurveH

/-- Both primes are old. No fresh-place reduction applies. -/
theorem two_old_primes : unreduced model charts (2*3) = 5 ∧
    unreduced model charts (2*3) - 4 = 1 := by
  have h := AddedPlace.H.2
  rw [AddedPlace.dimension, show AddedPlace.extra model (2*3) = [] by decide +kernel] at h
  have he : AddedPlace.equations model charts (2*3) [] =
      rows model.old charts (fun p => scalar p (2*3)) := by decide +kernel
  rw [he,List.append_nil] at h
  exact ⟨h,by rw [show unreduced model charts (2*3) = 5 from h]⟩

end CurveH

end TwistCompatibility.Genus2.Curves
