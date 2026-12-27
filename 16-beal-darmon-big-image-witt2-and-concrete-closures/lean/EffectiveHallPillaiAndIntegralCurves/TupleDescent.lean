import Mathlib
import EffectiveHallPillaiAndIntegralCurves.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.TupleDescent

variable {X F V Z : Type*}

/-- Prescribing the constant removes the need to enumerate small points
on a target of general type. Here B bounds the negative part of the
canonical height on the chosen pluricanonical chart. -/
theorem forced (P : Interfaces.VojtaData X F V Z)
    (A : Interfaces.EffectiveTruncatedVojta P) (dim : 0 < P.dimension)
    (c : ℤ) (x : X) (hd : P.relativeDegree (P.fieldOf x) ≤ 1)
    (same : P.logCanonical x = P.bigHeight x)
    {B : ℝ} (low : -B ≤ P.bigHeight x)
    (small : Interfaces.localCost P x + c < -B/2) :
    x ∈ P.locus (A.prescribe dim 1 (1/2) c) := by
  by_contra hout
  have h := (A.prescribed dim 1 (1/2) c le_rfl (by norm_num)).2.2 x hd hout
  rw [same] at h
  norm_num at h
  linarith

/-- The qualitative assertion needs a further finite geometric complement
if used on the whole point set. -/
theorem finiteExtension {L : Type*} {Y : L → Type*} {fg : L → Prop}
    {exc : ∀ l, Set (Y l)} (C : Interfaces.StrongBombieriLang Y fg exc)
    {l : L} (hl : fg l) (h : (exc l).Finite) : (Set.univ : Set (Y l)).Finite := by
  rw [← Set.union_compl_self (exc l)]
  exact h.union (C.finite l hl)

def entries (U : Set X) (xs : List X) : Prop := ∀ x ∈ xs, x ∈ U

def slice (T : Set X) (bad : List X → Prop) (pref : List X) (k : ℕ) : Set X :=
  {x | x ∈ T ∧ ∀ ys, ys.length = k → entries T ys → bad (pref ++ x :: ys)}

/-- A proper relation containing every rational tuple produces a proper
one-coordinate slice over a rational prefix. -/
theorem rationalPrefixSlice {R T : Set X} (inc : R ⊆ T) (n : ℕ)
    (bad : List X → Prop)
    (allBad : ∀ xs, xs.length = n → entries R xs → bad xs)
    (missing : ∃ xs, xs.length = n ∧ entries T xs ∧ ¬bad xs) :
    ∃ pref k, pref.length + 1 + k = n ∧ entries R pref ∧
      R ⊆ slice T bad pref k ∧ ¬T ⊆ slice T bad pref k := by
  induction n generalizing bad with
  | zero =>
    obtain ⟨xs,hl,_,h⟩ := missing
    have he := List.length_eq_zero_iff.mp hl
    subst xs
    exact (h (allBad [] rfl (by simp [entries]))).elim
  | succ n ih =>
    by_cases hh : ∀ x ∈ R, ∀ ys : List X, ys.length = n → entries T ys → bad (x::ys)
    · refine ⟨[], n, by simp [Nat.add_comm], by simp [entries], fun x hx => ⟨inc hx, hh x hx⟩, ?_⟩
      intro sub
      obtain ⟨xs,hl,ht,h⟩ := missing
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        have hx := sub (ht x (by simp))
        exact h (hx.2 xs (by simpa using hl) (fun z hz => ht z (List.mem_cons_of_mem _ hz)))
    · push Not at hh
      obtain ⟨x,hx,ys,hy,ht,hn⟩ := hh
      have ac : ∀ zs : List X, zs.length = n → entries R zs → bad (x::zs) := by
        intro zs hz hr
        apply allBad _ (by simp [hz])
        simpa [entries] using And.intro hx hr
      obtain ⟨p,k,hp,hr,sub,proper⟩ :=
        ih (fun zs => bad (x::zs)) ac ⟨ys,hy,ht,hn⟩
      exact ⟨x::p, k, by simp only [List.length_cons]; omega,
        by simpa [entries] using And.intro hx hr, sub, proper⟩

theorem countBySlices {T K : Set X} (R : Finset X) (inc : (R : Set X) ⊆ T)
    (rational : (R : Set X) ⊆ K)
    (n B : ℕ) (bad : List X → Prop)
    (allBad : ∀ xs, xs.length = n → entries (R : Set X) xs → bad xs)
    (missing : ∃ xs, xs.length = n ∧ entries T xs ∧ ¬bad xs)
    (step : ∀ pref k, pref.length + 1 + k = n → entries (R : Set X) pref →
      ¬T ⊆ slice T bad pref k → ∀ S : Finset X,
      (S : Set X) ⊆ K → (S : Set X) ⊆ slice T bad pref k → S.card ≤ B) :
    R.card ≤ B := by
  obtain ⟨pref,k,hl,hp,sub,h⟩ := rationalPrefixSlice inc n bad allBad missing
  exact step pref k hl hp h R rational sub

end EffectiveHallPillaiAndIntegralCurves.TupleDescent

#print axioms EffectiveHallPillaiAndIntegralCurves.TupleDescent.forced
#print axioms EffectiveHallPillaiAndIntegralCurves.TupleDescent.finiteExtension
#print axioms EffectiveHallPillaiAndIntegralCurves.TupleDescent.rationalPrefixSlice
#print axioms EffectiveHallPillaiAndIntegralCurves.TupleDescent.countBySlices
