import TwistCompatibility.Elliptic.Boundary.EqEliminate

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {a b n m g l k : ℕ}

/-- Sum the fixed-pivot stratum count over the l pivot frequencies.
The exponent is ρ + 2d + r, including the case of no upper rows. -/
theorem frequencies (A : System K n m g l) (d r : ℕ) :
    (∑ w, Fintype.card {p // (A.family w).stratum d r p}) ≤
      frequencyCost n m g * Fintype.card K ^ (g+l+2*d+r) := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    fun w _ => (A.family w).stratum_count d r).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,
    mul_left_comm,← pow_add,show l+(g+2*d+r) = g+l+2*d+r by omega]

def bound (n b : ℕ) := constant n b n 0

theorem uniform (hm : b = m+l) (hg : g ≤ n) :
    constant n m g l ≤ bound n b := by
  unfold bound constant frequencyCost chartCost
  rw [← hm,add_zero]
  have h : m ≤ b := by omega
  gcongr

namespace Problem
variable (A : Problem K a b n k)

/-- Either the specified outputs are inconsistent or we have a bijection,
an exact character-sum identity, and the prescribed rank decomposition. -/
theorem exact_expansion :
    (¬ ((∃ x u, A.U *ᵥ x + A.W *ᵥ u = A.cx) ∧ (∃ y v, A.U *ᵥ y + A.W *ᵥ v = A.cy)) ∧
      Nat.card {z // A.solutions z} = 0) ∨
    ∃ (m g : ℕ) (F : System K n m g A.W.rank),
      b = m + A.W.rank ∧ A.outputRank = g + A.W.rank ∧
      Nonempty ({z // A.solutions z} ≃ {z // F.good z}) ∧
      (Nat.card {z // A.solutions z} : ℤ) * (Fintype.card K : ℤ)^(n+b) =
        ∑ w, ∑ p, F.contribution w p := by
  by_cases h : (∃ x u, A.U *ᵥ x + A.W *ᵥ u = A.cx) ∧ (∃ y v, A.U *ᵥ y + A.W *ᵥ v = A.cy)
  · right
    obtain ⟨hx,hy⟩ := h
    obtain ⟨m,g,C,hm,hr,eq⟩ := output_rank A.U A.W
    obtain ⟨d,f,hf⟩ := eq A.cx hx
    obtain ⟨e,t,ht⟩ := eq A.cy hy
    let E := A.equivalence C f t d e hf ht
    refine ⟨m,g,A.system C f t d e,hm,hr,⟨E⟩,?_⟩
    rw [Nat.card_congr E,show n+b = n+m+A.W.rank by omega]
    exact System.expansion _
  · left
    refine ⟨h,?_⟩
    have : IsEmpty {z // A.solutions z} := by
      constructor
      rintro ⟨⟨x,y,u,v⟩,hx,hy,_⟩
      exact h ⟨⟨x,u,hx⟩,⟨y,v,hy⟩⟩
    simp

/-- Fixed-output estimate (9). There are n upper sites, b lower sites
and a prescribed rows of outputs in each coordinate. Each input shift
and local basis may be chosen independently. -/
theorem eq9 :
    Nat.card {z // A.solutions z} ≤
      bound n b * Fintype.card K ^ (n+b-A.outputRank) := by
  rcases A.exact_expansion with h | ⟨m,g,F,hm,hr,⟨E⟩,_⟩
  · exact h.2.le.trans (Nat.zero_le _)
  have hg := F.Y.rank_le_card_width
  rw [F.independent.rank_matrix,Fintype.card_fin,Fintype.card_fin] at hg
  rw [Nat.card_congr E,hr,show n+b-(g+A.W.rank) = n+m-g by omega]
  exact F.count.trans (Nat.mul_le_mul_right _ (uniform hm hg))

/-- Single constant for all finite characteristic-two fields, including
the prime field. This also covers arbitrary support restrictions. -/
theorem uniform_eq9 (n b : ℕ) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Fintype L] [CharP L 2] {a k : ℕ} (Q : Problem L a b n k),
      Nat.card {z // Q.solutions z} ≤ C * Fintype.card L ^ (n+b-Q.outputRank) :=
  ⟨bound n b,fun _ _ _ _ _ _ Q => Q.eq9⟩

end Problem
end TwistCompatibility.Elliptic.Boundary.EqNine
