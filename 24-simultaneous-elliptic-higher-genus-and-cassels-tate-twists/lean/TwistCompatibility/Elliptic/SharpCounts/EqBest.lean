import TwistCompatibility.Elliptic.SharpCounts.EqEstimate
import TwistCompatibility.Elliptic.GlobalPlaces.LowerBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

open TwistCompatibility.Upstream.Graph (Data)
variable {a b k : ℕ}

theorem rank_pos {P : Ports K a} {D : Data K k} {f : Fin k → K} {S : Finset (Fin k)}
    {p : Col K a} {v : Fin k → Upstream.Graph.V K} (hn : Ports.Normal D)
    (hS : 0 < S.card) (hv : P.Locus D f S p v) : 0 < (tests D f S).rank := by
  by_contra! h
  have ht := Nat.eq_zero_of_le_zero h
  rw [rank_eq_finrank_span_row,Submodule.finrank_eq_zero] at ht
  have hz (c : Fin 2) : (tests D f S).row c = 0 := by
    apply Submodule.mem_bot (R := K) |>.mp
    rw [← ht]
    exact Submodule.subset_span (Set.mem_range_self _)
  have he (i : ↥S) : D.e i = 0 := congrFun (hz 0) i
  have hf (i : ↥S) : f i = 0 := congrFun (hz 1) i
  obtain ⟨i,hi⟩ := card_pos.mp hS
  have hi' := he ⟨i,hi⟩
  have h0 := Ports.zero_row S (g := D.W i) hv.1 (funext fun j => hn.2 i j hi' (he j))
  apply (hv.2.2 i hi).2 hi'
  simp only [Ports.input,h0,hi',show f i = 0 from hf ⟨i,hi⟩,zero_smul,add_zero]

theorem short_locus (hb : b ≤ 3) : Chain.Uniform (b+1) (2^b) := by
  intro L hL hc hf k a P D f S hS hn he p
  obtain ⟨n,m,⟨O⟩⟩ := order_exists D S he
  have hs : n+m = S.card := by simpa using Fintype.card_congr O.e
  by_cases h : ∃ v, P.Locus D f S p v
  · obtain ⟨v,hv⟩ := h
    have hr := rank_pos hn (by omega : 0 < S.card) hv
    have hd : n+m-(O.problem P f hn p).outputRank ≤ 3 := by rw [O.rank_eq]; omega
    have h' := short_problem _ hd
    rw [O.rank_eq,hs] at h'
    rw [Nat.card_congr (O.locusEquiv P f hn p)]
    exact h'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hi : IsEmpty {v // P.Locus D f S p v} := ⟨fun u => h ⟨_,u.property⟩⟩
  simp

theorem optimal (hb : b ≤ 3) (C : ℕ) : Chain.Uniform (b+1) C ↔ 2^b ≤ C := by
  refine ⟨Chain.necessary,?_⟩
  intro h L hL hc hf k a P D f S hS hn he p
  exact (short_locus hb L P D f S hS hn he p).trans (Nat.mul_le_mul_right _ h)

theorem best_constants (C : ℕ) :
    (Chain.Uniform 2 C ↔ 2 ≤ C) ∧ (Chain.Uniform 3 C ↔ 4 ≤ C) ∧
      (Chain.Uniform 4 C ↔ 8 ≤ C) :=
  ⟨optimal (b := 1) (by decide) C, optimal (b := 2) (by decide) C, optimal (b := 3) (by decide) C⟩

end TwistCompatibility.Elliptic.SharpCounts
