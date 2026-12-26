import TwistCompatibility.Elliptic.Boundary.EqRanks
import TwistCompatibility.Elliptic.Boundary.EqExamples
import TwistCompatibility.Elliptic.Boundary.EqSharp

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix
open TwistCompatibility.Upstream.Graph (Data)
open scoped Classical

variable {K : Type} [Field K] [CharP K 2] [Fintype K] {k a : ℕ}

/-- Fixed boundary data in the original support coordinates. The rank ρ
is computed from exactly the two rows e and f on the support. When the
locus is nonempty, the count has a character expansion with g constraints
on the upper variables and l pivots in the lower block. -/
theorem eq9 (P : Ports K a) (D : Data K k) (f : Fin k → K) (S : Finset (Fin k))
    (hn : Ports.Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1) (p : Fin a → K) :
    let ρ := (tests D f S).rank
    let N := Nat.card {v // P.Locus D f S p v}
    N ≤ bound S.card S.card * Fintype.card K ^ (S.card - ρ) ∧
    (N ≠ 0 → ∃ (n m g l : ℕ) (A : System K n m g l),
      S.card = n+m+l ∧ ρ = g+l ∧
      (N : ℤ) * (Fintype.card K : ℤ)^S.card = ∑ w, ∑ q, A.contribution w q ∧
      ∀ d r, (∑ w, Fintype.card {q // (A.family w).stratum d r q}) ≤
        frequencyCost n m g * Fintype.card K ^ (ρ+2*d+r)) := by
  intro ρ N
  refine ⟨fixed_output P f hn p he S,?_⟩
  intro h
  obtain ⟨n,b,⟨O⟩⟩ := order_exists D S he
  have hsize : n+b = S.card := by simpa using Fintype.card_congr O.e
  let Q := O.problem P f hn p
  have hN : N = Nat.card {z // Q.solutions z} := Nat.card_congr (O.locusEquiv P f hn p)
  rcases Q.exact_expansion with hz | ⟨m,g,A,hm,hr,_,hc⟩
  · exact (h (hN.trans hz.2)).elim
  have hρ : ρ = g+Q.W.rank := (O.rank_eq P f hn p).symm.trans hr
  refine ⟨n,m,g,Q.W.rank,A,by omega,hρ,?_,?_⟩
  · rw [hN,← hsize]
    exact hc
  · rw [hρ]
    exact frequencies A

/-- Three lower sites attain the exponent with ρ = 1. Formula (9) has no
exception at four lower sites. In contrast, omitting the nonzero lower
inputs loses a power bound already in the zero lower block. -/
theorem lower_examples :
    Nat.card {z // (Examples.exampleFamily K 2 1).solutions z} = Fintype.card K ^ 2 ∧
    Nat.card {z // (Examples.exampleFamily K 3 1).solutions z} = Fintype.card K ^ 3 ∧
    Nat.card {z // Examples.unrestricted (Examples.exampleFamily K 3 0) z} = Fintype.card K ^ 6 := by
  have h (m : ℕ) : Nat.card {z // (Examples.exampleFamily K m 1).solutions z} =
      Fintype.card K ^ m := by
    have e := (Examples.exponent_sharp K m).2
    rw [Examples.example_rank,Nat.add_sub_cancel] at e
    exact e
  exact ⟨h 2,h 3,(Examples.unrestricted_count K 3).1⟩

end TwistCompatibility.Elliptic.Boundary.EqNine
