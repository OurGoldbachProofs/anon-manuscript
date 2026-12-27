import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.HeightInputs

/-- A normalized coefficient scale, with the inverse gap constant as a multiplier. -/
def LangGap {X : Type*} (W : X → Prop) (hc : X → ℝ) (H L : ℝ) : Prop :=
  ∀ x, W x → H ≤ L * hc x

def HeightComparison {X : Type*} (h hc : X → ℝ) (A H : ℝ) : Prop :=
  ∀ x, |h x - hc x| ≤ A * H

def CanonicalLaw {X : Type*} (f : X → X) (hc : X → ℝ) (d : ℕ) : Prop :=
  ∀ x, hc (f x) = d * hc x

/-- The numerical form for one fixed variety, presentation, model and degree cap.
The point domain includes only points within that cap. -/
def TruncatedVojta {X : Type*} (outside : X → Prop)
    (logCanonical discr radical ample : X → ℝ) (eps C : ℝ) : Prop :=
  ∀ x, outside x → logCanonical x ≤ discr x + radical x + eps * ample x + C

def GeneratedDiscriminant {X : Type*} (discr cost : X → ℝ) (B : ℝ) : Prop :=
  ∀ x, discr x ≤ B * cost x

def BadReduction {V : Type*} (bad : Finset V) (weight : V → ℝ) (R H : ℝ) : Prop :=
  ∑ v ∈ bad, weight v ≤ R * H

def BoundedPreperiodic {X : Type*} (f : X → X) (B : ℕ) : Prop :=
  ∀ S : Finset X, (∀ x ∈ S, ¬ Function.Injective (fun i : ℕ => f^[i] x)) → S.card ≤ B

theorem periodBound {X : Type*} (f : X → X) {B t : ℕ} (x : X)
    (hb : BoundedPreperiodic f B) (ht : 0 < t) (hx : f^[t] x = x)
    (hinj : Set.InjOn (fun i : ℕ => f^[i] x) (Finset.range t : Set ℕ)) : t ≤ B := by
  classical
  let s := (Finset.range t).image (fun i => f^[i] x)
  have hs : s.card = t := (Finset.card_image_iff.mpr hinj).trans (Finset.card_range t)
  rw [← hs]
  apply hb
  intro y hy hi
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  have h : f^[t] (f^[i] x) = f^[0] (f^[i] x) := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx]
    rfl
  exact ht.ne' (hi h)

theorem iteratedScale {X : Type*} {f : X → X} {hc : X → ℝ} {d : ℕ}
    (law : CanonicalLaw f hc d) (x : X) (n : ℕ) :
    hc (f^[n] x) = (d : ℝ)^n * hc x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', law, ih, pow_succ]
    ring

theorem normalizedError {X : Type*} {f : X → X} {h hc : X → ℝ}
    {W : X → Prop} {d : ℕ} {A H L : ℝ} (hA : 0 ≤ A)
    (gap : LangGap W hc H L) (compare : HeightComparison h hc A H)
    (law : CanonicalLaw f hc d) {x : X} (hx : W x) (n : ℕ) :
    |h (f^[n] x) - (d : ℝ)^n * hc x| ≤ A * (L * hc x) := by
  rw [← iteratedScale law]
  exact (compare _).trans (mul_le_mul_of_nonneg_left (gap x hx) hA)

theorem countAfterExtension {D E C F loss : ℝ}
    (contact : C ≤ F + loss) (different : D + loss ≤ E) :
    D + C ≤ E + F := by
  linarith

theorem movingMarks {X : Type*} {outside : X → Prop}
    {logCanonical discr radical ample cost : X → ℝ}
    {eps C B r h base : ℝ} (hV : TruncatedVojta outside logCanonical discr radical ample eps C)
    (hD : GeneratedDiscriminant discr cost B) {x : X} (hx : outside x)
    (lower : (r - 2) * h ≤ logCanonical x + base)
    (small : eps * ample x ≤ h + base) :
    (r - 3) * h ≤ radical x + (B * cost x + 2 * base + C) := by
  linarith [hV x hx, hD x]

theorem discardBad {V : Type*} [DecidableEq V] (all bad : Finset V)
    (weight : V → ℝ) {R H target : ℝ} (hn : ∀ v, 0 ≤ weight v)
    (hb : BadReduction bad weight R H) (mass : target ≤ ∑ v ∈ all, weight v) :
    target - R * H ≤ ∑ v ∈ all \ bad, weight v := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := weight) (show all ⊆ all \ bad ∪ bad by
      intro v hv
      by_cases h : v ∈ bad <;> simp [h, hv]) (fun v _ _ => hn v)
  have hu : (∑ v ∈ all \ bad ∪ bad, weight v) =
      (∑ v ∈ all \ bad, weight v) + ∑ v ∈ bad, weight v :=
    Finset.sum_union (Finset.disjoint_left.mpr (fun _ h hm => (Finset.mem_sdiff.mp h).2 hm))
  rw [hu] at h
  unfold BadReduction at hb
  linarith

end UniformDynamicalOrbits.HeightInputs

#print axioms UniformDynamicalOrbits.HeightInputs.periodBound
#print axioms UniformDynamicalOrbits.HeightInputs.iteratedScale
#print axioms UniformDynamicalOrbits.HeightInputs.normalizedError
#print axioms UniformDynamicalOrbits.HeightInputs.countAfterExtension
#print axioms UniformDynamicalOrbits.HeightInputs.movingMarks
#print axioms UniformDynamicalOrbits.HeightInputs.discardBad
