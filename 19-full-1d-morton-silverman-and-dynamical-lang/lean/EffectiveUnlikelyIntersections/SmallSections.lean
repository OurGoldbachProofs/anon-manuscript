import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.SmallSections

variable {T S : Type*}

/-- A lower bound away from finitely many points on a curve. -/
def Away (h : T → ℝ) (b : ℝ) : Prop :=
  ∃ E : Finset T, ∀ t, t ∉ E → b ≤ h t

def RelativeBogomolov (q : T → ℝ) : Prop :=
  (∀ b : ℝ, 0 < b → {t | q t < b}.Infinite) → {t | q t = 0}.Infinite

def SuccessiveMinima (graph : ℕ → T → ℝ) (volume : ℕ → ℝ) : Prop :=
  ∀ n b, Away (graph n) b → b ≤ 2 * volume n

def SectionExistence (volume : ℕ → ℝ) (valid : ℕ → ℝ → S → Prop) : Prop :=
  ∀ n b, b < volume n → ∃ s, valid n b s

def EvaluationBound (valid : ℕ → ℝ → S → Prop) (graph : ℕ → T → ℝ)
    (zeros : ℕ → S → Finset T) : Prop :=
  ∀ n b s, valid n b s → ∀ t, t ∉ zeros n s → b < graph n t

def GraphControl (H q : T → ℝ) (graph : ℕ → T → ℝ) (d A : ℝ) : Prop :=
  ∀ n t, H t ≤ graph n t ∧ d^n * q t ≤ graph n t + A*(H t + 1)

theorem positive_gap {q : T → ℝ} (h : RelativeBogomolov q)
    (finite : {t | q t = 0}.Finite) : ∃ b, 0 < b ∧ Away q b := by
  classical
  by_contra hnone
  apply finite.not_infinite
  apply h
  intro b hb
  by_contra hf
  have hfin : {t | q t < b}.Finite := Set.not_infinite.mp hf
  apply hnone
  refine ⟨b, hb, hfin.toFinset, ?_⟩
  intro t ht
  exact le_of_not_gt fun hlt => ht (hfin.mem_toFinset.mpr hlt)

theorem amplify {H q : T → ℝ} {graph : ℕ → T → ℝ} {d A ε : ℝ}
    (hd : 1 < d) (hA : 0 ≤ A) (ctrl : GraphControl H q graph d A)
    (gap : Away q ε) (pos : 0 < ε) (L : ℝ) : ∃ n, Away (graph n) L := by
  obtain ⟨E, hE⟩ := gap
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((L+A*(L+1)) / ε) hd
  have hu := (div_lt_iff₀ pos).mp hn
  refine ⟨n, E, ?_⟩
  intro t ht
  obtain ⟨floorH, upper⟩ := ctrl n t
  by_contra! low
  have hq := mul_le_mul_of_nonneg_left (hE t ht) (pow_nonneg (by linarith : 0 ≤ d) n)
  have hE' := mul_le_mul_of_nonneg_left (add_le_add_left (floorH.trans low.le) 1) hA
  linarith only [hE', hq, hu, upper, low]

theorem section_search {H q : T → ℝ} {graph : ℕ → T → ℝ} {d A : ℝ}
    {volume : ℕ → ℝ} {valid : ℕ → ℝ → S → Prop}
    (hd : 1 < d) (hA : 0 ≤ A) (ctrl : GraphControl H q graph d A)
    (bog : RelativeBogomolov q) (finite : {t | q t = 0}.Finite)
    (zhang : SuccessiveMinima graph volume) (hs : SectionExistence volume valid)
    (b : ℝ) : ∃ n s, valid n b s := by
  obtain ⟨ε, hε, gap⟩ := positive_gap bog finite
  obtain ⟨n, h⟩ := amplify hd hA ctrl gap hε (2*b+1)
  exact ⟨n, hs n b (by linarith only [zhang n _ h])⟩

theorem certificate_cut {valid : ℕ → ℝ → S → Prop} {graph : ℕ → T → ℝ}
    {zeros : ℕ → S → Finset T} {q : T → ℝ} {n : ℕ} {s : S} {b : ℝ}
    (product : EvaluationBound valid graph zeros) (hs : valid n b s)
    (upper : ∀ t, q t = 0 → graph n t ≤ b)
    (t : T) (ht : q t = 0) : t ∈ zeros n s := by
  by_contra h
  exact (product n b s hs t h).not_ge (upper t ht)

theorem exact_filter {q : T → ℝ} (Z : Finset T) [DecidablePred fun t => q t = 0]
    (cut : ∀ t, q t = 0 → t ∈ Z) (t : T) :
    t ∈ Z.filter (fun x => q x = 0) ↔ q t = 0 := by
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨cut t h, h⟩⟩

end EffectiveUnlikelyIntersections.SmallSections

#print axioms EffectiveUnlikelyIntersections.SmallSections.positive_gap
#print axioms EffectiveUnlikelyIntersections.SmallSections.amplify
#print axioms EffectiveUnlikelyIntersections.SmallSections.section_search
#print axioms EffectiveUnlikelyIntersections.SmallSections.certificate_cut
#print axioms EffectiveUnlikelyIntersections.SmallSections.exact_filter
