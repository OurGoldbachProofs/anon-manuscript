import TwistCompatibility.Elliptic.Analytic.ShortWindowGRH
import TwistCompatibility.Genus2.Minors.CombinedCriterion
import TwistCompatibility.Genus2.Family.HBound
import TwistCompatibility.Genus2.Family.SignedPrimes

noncomputable section
namespace TwistCompatibility.Genus2.ShortWindow
open Elliptic.Analytic Minors.Combined
open scoped Classical

variable {V ι β : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [Fintype ι] {S : Finset ℕ} {C X : ℝ} {N : ℕ}

/-- The sign has been absorbed into the residue and orientation.
Rank zero and frozen high-rank positions still occupy coordinates. -/
structure Layout (S : Finset ℕ) (D : Data V ι) where
  sites : ι ⊕ Fin D.k ≃ ↥S
  residue : (ZMod 8)ˣ
  orientation : ↥S → ℤˣ

variable {D : Data V ι}

def encode (L : Layout S D) (I : Finset (Fin D.k)) : Label S :=
  (L.residue,fun p => if D.points I (L.sites.symm p) then -(L.orientation p) else L.orientation p)

theorem signs (L : Layout S D) (I : Finset (Fin D.k)) (j : ι ⊕ Fin D.k) :
    (encode L I).2 (L.sites j) = if D.points I j then
      -(L.orientation (L.sites j)) else L.orientation (L.sites j) := by
  simp [encode]

theorem distinct (L : Layout S D) : Function.Injective (encode L) := by
  intro I J he
  ext i
  have ht := congrArg (fun a : Label S => a.2 (L.sites (.inr i))) he
  rw [signs,signs] at ht
  have hn : -(L.orientation (L.sites (.inr i))) ≠ L.orientation (L.sites (.inr i)) := by
    intro h
    have e := congrArg Units.val h
    rw [Units.val_neg] at e
    exact (L.orientation (L.sites (.inr i))).ne_zero (by omega)
  simp only [Input.points,Sum.elim_inr,decide_eq_true_eq] at ht
  split_ifs at ht <;> grind

variable (hs : OddSupport S) (data : β → Data V ι) (layout : ∀ b, Layout S (data b))

def attains (n q : ℕ) : Prop :=
  ∃ b I, matchesClass hs (encode (layout b) I) q ∧ (data b).value I = n

theorem feasible (H : DirichletCharSumGRH C) (hN : ∏ p ∈ S, p ≤ N)
    (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) (n : ℕ) :
    (∃ q ∈ window X, attains hs data layout n q) ↔ ∃ b I, (data b).value I = n := by
  constructor
  · rintro ⟨_,_,b,I,_,he⟩
    exact ⟨b,I,he⟩
  rintro ⟨b,I,hi⟩
  obtain ⟨q,hq,ha,hb,hc⟩ := exists_prime H hs (encode (layout b) I) hN hx hlarge
  exact ⟨q,(mem_window (by linarith : 0 ≤ X)).mpr ⟨hq,ha,hb⟩,b,I,hc,hi⟩

theorem minimum [Nonempty β] (H : DirichletCharSumGRH C) (hN : ∏ p ∈ S, p ≤ N)
    (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    IsLeast {n | ∃ q ∈ window X, attains hs data layout n q}
      (sInf (Set.range fun b => (data b).μ)) := by
  simp_rw [feasible hs data layout H hN hx hlarge]
  exact all_branches data

theorem zero_window (H : DirichletCharSumGRH C) (hN : ∏ p ∈ S, p ≤ N)
    (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    (∃ q ∈ window X, attains hs data layout 0 q) ↔ ∃ b, (data b).μ = 0 :=
  (feasible hs data layout H hN hx hlarge 0).trans (Minors.Combined.zero_iff data)

theorem one_window (H : DirichletCharSumGRH C) (hN : ∏ p ∈ S, p ≤ N)
    (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    (∃ q ∈ window X, attains hs data layout 1 q) ↔
      (∃ b, (data b).μ = 1) ∨ (∃ b, (data b).μ = 0 ∧ ∃ i, (data b).r i = 1) :=
  (feasible hs data layout H hN hx hlarge 1).trans (Minors.Combined.one_iff data)

theorem many (H : DirichletCharSumGRH C) (hN : ∏ p ∈ S, p ≤ N)
    (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) {n : ℕ}
    (hn : ∃ b I, (data b).value I = n) :
    X / (16 * 2 ^ S.card * Real.log (2 * X)) ≤
      ((window X).filter (attains hs data layout n)).card := by
  obtain ⟨b,I,hi⟩ := hn
  refine (prime_lower H hs (encode (layout b) I) hN hx hlarge).trans ?_
  exact Nat.cast_le.mpr (Finset.card_le_card
    (Finset.monotone_filter_right _ (fun q _ hq => ⟨b,I,hq,hi⟩)))

open Curves

def low (f : ℤ → ℕ) (X : ℝ) :=
  (window X).filter fun q : ℕ => f (q : ℤ) ≤ 1 ∨ f (-(q : ℤ)) ≤ 1

theorem excluded (f : ℤ → ℕ) (hf : ∀ q : ℕ, q.Prime → 2 ≤ f q ∧ 2 ≤ f (-(q : ℤ))) (X : ℝ) :
    low f X = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨hq,hs⟩ := Finset.mem_filter.mp hq
  have he := hf q (Finset.mem_filter.mp hq).2
  omega

theorem four_empty (X : ℝ) : low CurveD.sAlg X = ∅ ∧ low CurveF.sAlg X = ∅ ∧
    low CurveG.sAlg X = ∅ ∧ low CurveH.sAlg X = ∅ :=
  ⟨excluded _ CurveD.every_prime X,excluded _ CurveF.every_prime X,
    excluded _ CurveG.every_prime X,excluded _ CurveH.every_prime X⟩

end TwistCompatibility.Genus2.ShortWindow
