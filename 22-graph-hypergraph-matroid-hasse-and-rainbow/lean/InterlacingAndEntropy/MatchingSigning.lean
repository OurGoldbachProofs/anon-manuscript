module
public import InterlacingAndEntropy.MatchingSelectionLaw
public import InterlacingAndEntropy.EntropyMixedSigning

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real



open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def characteristic (s : G.edgeSet → Bool) : ℂ[X] := (signed (R := ℂ) G s).charpoly

theorem signing_stable : StableFamily (characteristic G) := by
  intro w hw
  apply Mixed.signing_ne G w hw.1
  intro e
  simpa [add_comm] using hw.2 e

theorem signing_conjugate : ConjugateFamily (characteristic G) := by
  intro s z
  rw [characteristic,Matrix.eval_charpoly,Matrix.eval_charpoly,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply,signed]
  split_ifs <;> simp

/-- Every product law, allowing deterministic coordinates and biased edges. -/
theorem signing_real (w : G.edgeSet → Bool → ℝ) (h : Law w) :
    RealSplit (mixture (characteristic G) w) :=
  mixture_split _ w h (signing_stable G) (signing_conjugate G)

theorem signing_mean :
    mixture (characteristic G) (fun _ _ => 1/2) = poly G univ := by
  unfold mixture characteristic
  simp only [prod_const,card_univ,G.card_edgeSet]
  rw [← mul_sum]
  simp only [one_div, ofReal_inv, ofReal_ofNat, inv_pow]
  exact charpoly_mean G

/-- The one-sided signing theorem, with sharp treatment of isolated
vertices and components consisting of a single edge. -/
theorem signing_exists {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    ∃ s : G.edgeSet → Bool, Cap (characteristic G s) (radius d) := by
  let w : G.edgeSet → Bool → ℝ := fun _ _ => 1/2
  have hw : Law w := by
    constructor
    · intro e i
      norm_num [w]
    · intro e
      norm_num [w]
  have hn : ∀ v ∈ (univ : Finset V), (nbr G univ v).card ≤ d := by
    intro v _
    have he : nbr G univ v = G.neighborFinset v := by
      ext u
      simp [mem_nbr]
    rw [he,G.card_neighborFinset_eq_degree]
    exact hd v
  have hc : Cap (mixture (characteristic G) w) (radius d) := by
    rw [show mixture (characteristic G) w = _ from signing_mean G]
    exact fun z hz => (re_le_norm z).trans (heilmann_lieb G hn hz)
  obtain ⟨s,_,hs⟩ := independent _ hw
    (fun s => Matrix.charpoly_monic _) (fun s => Matrix.charpoly_natDegree_eq_dim _)
    (signing_stable G) (signing_conjugate G) hc
  exact ⟨s,hs⟩

end InterlacingAndEntropy.Matching
