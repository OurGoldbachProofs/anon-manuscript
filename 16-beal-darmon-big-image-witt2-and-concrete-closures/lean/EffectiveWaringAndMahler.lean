import Mathlib
import EffectiveWaringAndMahler.AdjacentIntegers
import EffectiveWaringAndMahler.CircleSeries
import EffectiveWaringAndMahler.FermatHeights
import EffectiveWaringAndMahler.HigherSigned
import EffectiveWaringAndMahler.LikePowers
import EffectiveWaringAndMahler.LocalLifting
import EffectiveWaringAndMahler.MomentFibres
import EffectiveWaringAndMahler.OddPrimeSums
import EffectiveWaringAndMahler.PrimitiveQuartics
import EffectiveWaringAndMahler.SmallSums

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler

/-- Classical upper-bound input only in the range to which the criterion applies. -/
def classicalCriterion : Prop := ∀ k : ℕ, 6 ≤ k →
  PowerLists.residue k+PowerLists.whole k+2 ≤ 2^k →
  PowerLists.universal k (PowerLists.idealCount k)

def idealAt (k : ℕ) := IsLeast {s | PowerLists.universal k s} (PowerLists.idealCount k)

theorem squareMinimum : IsLeast {s | PowerLists.universal 2 s} 4 := by
  constructor
  · intro n
    obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares n
    refine ⟨[a,b,c,d],by simp,?_⟩
    simpa [PowerLists.totalPower,add_assoc] using he
  · intro s h
    exact PowerLists.idealLower (by decide : 1 ≤ 2) h

theorem beyondThreshold (abc : Interfaces.EffectiveABC) (dpn : classicalCriterion)
    (k : ℕ) (hk : MahlerDistance.mahlerLimit < k) : idealAt k := by
  have h6 : 6 ≤ k := (by decide : 6 ≤ 32).trans ((le_max_left _ _).trans hk.le)
  have ht := MahlerDistance.strongCriterion abc hk
  clear hk
  refine ⟨dpn k h6 (by omega),?_⟩
  exact fun _ h => PowerLists.idealLower (by omega : 1 ≤ k) h

theorem finiteReduction (abc : Interfaces.EffectiveABC) (dpn : classicalCriterion)
    (small : ∀ k : ℕ, 3 ≤ k → k ≤ 5 → PowerLists.universal k (PowerLists.idealCount k)) :
    (∀ k : ℕ, 1 ≤ k → idealAt k) ↔
    ∀ k : ℕ, 6 ≤ k → k ≤ MahlerDistance.mahlerLimit → idealAt k := by
  constructor
  · exact fun h k hk _ => h k (by omega)
  intro h k hk
  by_cases ht : 6 ≤ k
  · rcases le_or_gt k MahlerDistance.mahlerLimit with he|he
    · exact h k ht he
    · exact beyondThreshold abc dpn k he
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl|rfl|hh
  · exact ⟨PowerLists.firstDegree.1,fun s hs => PowerLists.firstDegree.2 s hs⟩
  · exact squareMinimum
  · exact ⟨small k hh (by omega),fun _ hs => PowerLists.idealLower hk hs⟩

theorem localMinimum {r : ℕ} (hr : 2 ≤ r) :
    IsLeast {s | DyadicPowers.primitiveLocal (2^r) s} (2^(r+2)) := by
  refine ⟨?_,fun s h => DyadicPowers.gammaLower r s hr h⟩
  intro p hp a ha n
  by_cases h : p = 2
  · subst p;exact LocalLifting.unitAtTwo r a n
  · exact OddPrimeSums.unitAtOddPrime hp h r a n ha

theorem waringTransfer (vm : Interfaces.VinogradovMeanValue) {d m s : ℕ}
    (hd : 3 ≤ d) (hm : m < d)
    (hs : d*(d-1)+(2*d+m*(m-1))/(m+1) < s)
    {P : ℕ → ℕ} {I : ℕ → ℕ → ℝ} (A : MinorArcBounds.BroadArcs d m P I)
    (B : CircleSeries.Dissection d s P I)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ CircleSeries.prediction d s n (P n)) :
    PowerLists.eventual d s :=
  CircleSeries.eventuallyRepresented
    (CircleSeries.asymptoticFromArcs vm hd hm ((ArcExponents.strictTest hm).mpr hs) A B) hl

/-- Independent transfer from a moment for the single monomial.
The Fourier dissection here uses only narrow major arcs. -/
theorem singleTransfer {d s : ℕ} {P : ℕ → ℕ} (hp : Filter.Tendsto P Filter.atTop Filter.atTop)
    (M : CircleSeries.SingleDegreeMoments d P) {major minor : ℕ → ℝ}
    (splitCount : ∀ n, CircleSeries.relativeCount d s n (P n) = major n + minor n)
    (hmaj : Filter.Tendsto (fun n => major n - CircleSeries.prediction d s n (P n))
      Filter.atTop (nhds 0))
    {σ : ℝ} (hσ : 0 < σ) (hs : 2*d < s)
    (weyl : ∀ᶠ n in Filter.atTop, |minor n| ≤
      CircleSeries.singleMoment d (P n) / (P n : ℝ)^(σ*((s:ℝ)-2*d)))
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ CircleSeries.prediction d s n (P n)) :
    PowerLists.eventual d s := by
  have hw : (2:ℝ)*d < s := by exact_mod_cast hs
  have ht := hmaj.add (CircleSeries.singleMomentDecay hp M (mul_pos hσ (sub_pos.mpr hw)) weyl)
  rw [zero_add] at ht
  apply CircleSeries.eventuallyRepresented _ hl
  apply ht.congr'
  filter_upwards with n
  simp only [splitCount]
  ring

end EffectiveWaringAndMahler

#print axioms EffectiveWaringAndMahler.squareMinimum
#print axioms EffectiveWaringAndMahler.beyondThreshold
#print axioms EffectiveWaringAndMahler.finiteReduction
#print axioms EffectiveWaringAndMahler.localMinimum
#print axioms EffectiveWaringAndMahler.waringTransfer
#print axioms EffectiveWaringAndMahler.singleTransfer
