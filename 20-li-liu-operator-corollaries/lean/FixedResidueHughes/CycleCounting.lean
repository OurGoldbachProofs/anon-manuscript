import FixedResidueHughes.TraceRange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FixedResidueHughes

theorem positionPrice (b r l f : ℚ) (hb : b ≤ 2*r)
    (hf : f ≤ 0) (ho : f+l ≤ 2*r) :
    f + max 0 (l-b) ≤ 2*r-b := by
  rw [add_max]
  exact max_le (by linarith) (by linarith)

theorem numeratorWidth (V r h : ℚ) :
    h+2*V-4*r=2*V-2*r+(h-2*r) := by ring

theorem frequencyMultiplicity (u r H : ℚ) (hu : 0 ≤ u)
    (hv : u ≤ 2*r) (hh : 2*r ≤ H) :
    u ≤ min H (2*u) ∧ u+H-2*r ≤ H := by
  refine ⟨le_min ?_ ?_,?_⟩ <;> linarith

/-- On crossing the length of the numerator only two nested
subsets of the frequency variables are needed. -/
theorem divisorCrossover (v m t t' loss : ℚ)
    (h : m ≤ t+t'+2*loss) :
    v/2 ≤ t+loss ∨ v/2 ≤ t'+v-m+loss := by
  by_cases hh : v/2 ≤ t+loss
  · exact Or.inl hh
  · exact Or.inr (by linarith)

theorem adjacentWidths (r z w u t t' : ℚ) (hz : 0 ≤ z)
    (hu : u ≤ 2*r) (h : w+z ≤ t) (h' : w+u+z ≤ t') :
    2*(w+u)-2*r+z ≤ t+t' := by linarith

theorem twoWidths (r e u : ℚ) (hr : 0 ≤ r) (he : 0 ≤ e) (hu : u ≤ 2*r) :
    let H := 2*r-e
    H+2*u ≤ H+(H+min H (2*u))+2*e := by
  dsimp only
  rcases le_total (2*r-e) (2*u) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem clearedPair (a b h h' : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (h:ℚ)/a^2 = (h':ℚ)/b^2 ↔ h*b^2=h'*a^2 := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

theorem exactLast {K : Type} [Field K] (S a u v : K) (ha : a ≠ 0)
    (h : S+a*u=0) (h' : S+a*v=0) : u=v := by
  exact mul_left_cancel₀ ha (add_left_cancel (h.trans h'.symm))

theorem incidenceCount (v k r : ℚ) (h : 2*v ≤ 4*k*r) :
    v ≤ 2*k*r := by linarith

def positionGain (r z u c : ℚ) := min (2*r+z-u) (u+c)

theorem positionIdentity (r z u c : ℚ) :
    min (2*r+z) (2*u+c)-u = positionGain r z u c := by
  unfold positionGain
  rcases le_total (2*r+z) (2*u+c) with h|h
  · rw [min_eq_left h, min_eq_left (by linarith : 2*r+z-u ≤ u+c)]
  · rw [min_eq_right h, min_eq_right (by linarith : u+c ≤ 2*r+z-u)]
    ring

theorem singleCharge (r z u c old fresh : ℚ)
    (hz : 0 ≤ z) (ho : 0 ≤ old) (hf : 0 ≤ fresh)
    (h₁ : r ≤ u+c+old) (h₂ : u ≤ r+fresh) :
    r-positionGain r z u c ≤ old+fresh := by
  unfold positionGain
  have h : r-(old+fresh) ≤ min (2*r+z-u) (u+c) :=
    le_min (by linarith) (by linarith)
  linarith

theorem cheapStage (r z u c : ℚ) (hu : u ≤ 2*r)
    (h : positionGain r z u c < z) : positionGain r z u c = u+c := by
  unfold positionGain at *
  exact min_eq_right (by rcases min_lt_iff.mp h with h'|h' <;> linarith)

theorem phaseCover (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min c (a+b) ≤ min c a + min c b := by
  rcases le_total c a with h|h
  · rw [min_eq_left h]
    exact le_add_of_le_of_nonneg (min_le_left _ _) (le_min hc hb)
  · rw [min_eq_right h]
    rcases le_total c b with h'|h'
    · rw [min_eq_left h']
      exact le_add_of_nonneg_of_le ha (min_le_left _ _)
    · rw [min_eq_right h']; exact min_le_right _ _

theorem fourStage (r z u v blue red A : ℚ)
    (hz : 0 ≤ z) (ha : 0 ≤ A) (h : u+v ≤ 2*r)
    (h₁ : 2*r ≤ u+v+blue+red+A)
    (h₂ : u ≤ v+red+A) (h₃ : v ≤ u+blue+A) :
    2*r ≤ A+positionGain r z u blue + positionGain r z v red := by
  unfold positionGain
  rcases le_total (2*r+z-u) (u+blue) with p|p
  · rw [min_eq_left p]
    rcases le_total (2*r+z-v) (v+red) with q|q
    · rw [min_eq_left q]; linarith
    · rw [min_eq_right q]; linarith
  · rw [min_eq_right p]
    rcases le_total (2*r+z-v) (v+red) with q|q
    · rw [min_eq_left q]; linarith
    · rw [min_eq_right q]; linarith

theorem chargedStages (k r z A S : ℚ) (hk : 3 ≤ k) (hz : 0 ≤ z)
    (h : (2*k-1)*z < 2*r) (ha : A ≤ (2*k-2)*z)
    (hS : (k-1)*(2*r-A)-A/4 ≤ S) : (2*k-1)*z < S+A := by
  have h₁ : z < 2*r-A := by linarith
  have h₂ := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h₁.le)
  have h₃ := mul_nonneg (sub_nonneg.mpr hk) hz
  linarith

theorem allOld (k r z A S : ℚ) (hk : 2 ≤ k) (h : (2*k-1)*z < 2*r)
    (hS : (k-1)*(2*r-A) ≤ S) (hp : 0 ≤ S) : (2*k-1)*z < S+A := by
  rcases le_total (2*r) A with p|p
  · linarith
  have := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr p)
  linarith

theorem chooseStart {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℚ) (a : ℚ)
    (h : 4*(∑ i, f i) ≤ (Fintype.card ι:ℚ)*a) :
    ∃ i, f i ≤ a/4 := by
  by_contra! ha
  have hl := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
    (fun i _ => ha i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
  linarith

theorem finalPayment (k z b A L S : ℚ)
    (hs : z ≤ S) (hb : (2*k-2)*z < b)
    (hp : min A b ≤ L) (h : A ≤ (2*k-2)*z → (2*k-1)*z < S+A) :
    (2*k-1)*z < S+L := by
  rcases le_total A b with ha|ha
  · rw [min_eq_left ha] at hp
    rcases le_or_gt A ((2*k-2)*z) with h'|h'
    · linarith [h h']
    · linarith
  · rw [min_eq_right ha] at hp
    linarith

theorem oldPosition (r b A S : ℚ) (h : r ≤ b) (ha : r-A ≤ S) (hs : 0 ≤ S) :
    r-min A b ≤ S := by
  rcases le_total A b with h'|h'
  · rw [min_eq_left h']; exact ha
  · rw [min_eq_right h']; linarith

theorem doubleLabel (x y z a b c : ℚ)
    (hx : x+y+z = x+b+c) (hy : x+y+z = a+y+c) (hz : x+y+z = a+b+z) :
    x=a ∧ y=b ∧ z=c := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem chargeFourth (r ur ub vr vb ar ab gr gb : ℚ)
    (hr : ur+vr+gr+ar=r) (hb : ub+vb+gb+ab=r)
    (h₃ : 0 ≤ ar) (h₄ : 0 ≤ ab)
    (h₅ : 0 ≤ gr) (h₆ : 0 ≤ gb) (h₇ : 0 ≤ ur) (h₈ : 0 ≤ vb) :
    let A := 2*ur+2*vb+ar+ab
    let u := ur+ub
    let v := vr+vb
    0 ≤ A ∧ u+v ≤ 2*r ∧ 2*r ≤ u+v+gb+gr+A ∧ u ≤ v+gr+A ∧ v ≤ u+gb+A := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith


theorem nonunitCharge (r z u c old fresh bad : ℚ)
    (hz : bad ≤ z) (ho : 0 ≤ old) (hf : 0 ≤ fresh)
    (h₁ : r ≤ u+c+old) (h₂ : u ≤ r+fresh+bad) :
    r-positionGain r z u c ≤ old+fresh := by
  unfold positionGain
  have h : r-(old+fresh) ≤ min (2*r+z-u) (u+c) := le_min (by linarith) (by linarith)
  linarith

theorem firstCharge (r z u c old new A : ℚ)
    (ho : 0 ≤ old) (h₁ : r ≤ u+c+old) (h₂ : u ≤ r+new)
    (h₃ : new ≤ A/4+z/2) :
    r-positionGain r z u c ≤ old+max 0 (A/4-z/2) := by
  unfold positionGain
  have hp := le_max_left (0:ℚ) (A/4-z/2)
  have hq := le_max_right (0:ℚ) (A/4-z/2)
  have h : r-(old+max 0 (A/4-z/2)) ≤ min (2*r+z-u) (u+c) :=
    le_min (by linarith) (by linarith)
  linarith

theorem movingStart (k r z A S : ℚ) (hk : 2 ≤ k) (hz : 0 ≤ z)
    (h : (2*k-1)*z < 2*r) (ha : A ≤ (2*k-2)*z)
    (hS : (k-1)*(2*r-A)-max 0 (A/4-z/2) ≤ S) : (2*k-1)*z < S+A := by
  have h₁ : z < 2*r-A := by linarith
  have h₂ := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h₁.le)
  have h₃ := mul_nonneg (sub_nonneg.mpr hk) hz
  rcases le_total 0 (A/4-z/2) with ht|ht
  · rw [max_eq_right ht] at hS; linarith
  · rw [max_eq_left ht] at hS; linarith

theorem totalPeriod (k r z V single : ℚ) (hd : 2*V ≤ 4*k*r+single)
    (hs : single ≤ 2*k*z) : 2*V ≤ 4*k*r+2*k*z := by linarith

theorem periodTail (k r δ η z : ℚ)
    (hk : 2 ≤ k) (hr : δ+η < r) (hp : 0 < r)
    (hz : 0 ≤ z) (hc : z ≤ 2*δ)
    (h : 2*fullCost k r δ < basePower δ r) :
    4*k*r+2*k*z+(2*k-1)*z < 1/2-η := by
  unfold fullCost basePower at h
  have hh := mul_nonneg (sub_nonneg.mpr hk) hp.le
  have hf := mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hc)
  linarith

theorem cutoffIdentity (k r z V : ℚ) :
    V+(2*k)*(2*r+z)-4*k*r-(2*r+z)-(V-2*r)=(2*k-1)*z := by ring

theorem singletonDeletion (a b z : ℚ) (h : z < a+b) :
    z+a-(2*a+b) < 0 := by linarith

open Finset

/-- Sum nonnegative label weights after interchanging positions and labels. -/
theorem weightedIncidences {I J : Type} [Fintype I] [Fintype J]
    (weight : J → ℚ) (hits : I → J → ℚ) (m : ℚ)
    (hw : ∀ j, 0 ≤ weight j) (hm : ∀ j, ∑ i, hits i j ≤ m) :
    ∑ i, ∑ j, hits i j * weight j ≤ m * ∑ j, weight j := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm j) (hw j)

/-- Each label can contribute at most once per slot. -/
theorem noDoubleCharge {I : Type} [Fintype I] (a b : I → ℚ)
    (h : ∀ i, a i + b i ≤ 1) :
    (∑ i, a i) + (∑ i, b i) ≤ (Fintype.card I : ℚ) := by
  rw [← sum_add_distrib]
  simpa using (sum_le_sum (s := univ) (fun i _ => h i))

theorem stageSum {I : Type} [Fintype I] (k r z A : ℚ) (p o : I → ℚ)
    (hc : (Fintype.card I : ℚ) = 2*k-2) (h : ∀ i, r-p i ≤ o i)
    (hs : ∑ i, o i ≤ (k-1)*A+max 0 (A/4-z/2)) :
    (k-1)*(2*r-A)-max 0 (A/4-z/2) ≤ ∑ i, p i := by
  have h' := (sum_le_sum (s := univ) (fun i _ => h i)).trans hs
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc] at h'
  linarith

theorem cycleSaving {I : Type} [Fintype I] [Nonempty I]
    (k r z b red blue : ℚ) (q S : I → ℚ)
    (hk : 2 ≤ k) (hz : 0 ≤ z) (hb : (2*k-2)*z < b)
    (hr : (2*k-1)*z < 2*r) (hb' : 0 ≤ b)
    (hR : 0 ≤ red) (hB : 0 ≤ blue)
    (hn : (Fintype.card I : ℚ) = 4*k)
    (hq : ∑ i, q i ≤ k*(red+blue)+2*k*z)
    (hS : ∀ i, 0 ≤ S i)
    (hsmall : ∀ i, S i < z → (k-1)*(2*r-(min b red+min b blue)) ≤ S i)
    (hlarge : ∀ i, q i ≤ (red+blue)/4+z/2 →
      (k-1)*(2*r-(red+blue))-max 0 ((red+blue)/4-z/2) ≤ S i) :
    ∃ i, (2*k-1)*z < S i + (min b red + min b blue) := by
  obtain ⟨i,hi⟩ := chooseStart q (red+blue+2*z) (by rw [hn]; linarith)
  refine ⟨i,?_⟩
  rcases lt_or_ge (S i) z with h|h
  · exact allOld k r z _ _ hk hr (hsmall i h) (hS i)
  · apply finalPayment k z b (red+blue) _ _ h hb
    · rw [min_comm (red+blue)]
      exact phaseCover red blue b hR hB hb'
    · intro ha
      exact movingStart k r z (red+blue) (S i) hk hz hr ha (hlarge i (by linarith))

theorem squareOverlap (δ η r : ℚ) (hu : δ ≤ 1/200)
    (hη : η ≤ δ+1/50000)
    (hl : 101/10000 ≤ r) (hh : r ≤ 11/1000) :
    η+δ < r ∧ 2*(fullCost 1 r δ + (η-δ)) < basePower δ r := by
  unfold fullCost basePower
  constructor <;> linarith

theorem merikoskiUpper :
    (1/8+1/39-5/8000 : ℚ) = 9361/62400 ∧
    (3/20 : ℚ) < 9361/62400 ∧ (9361/62400 : ℚ) < 151/1000 := by norm_num

end FixedResidueHughes
