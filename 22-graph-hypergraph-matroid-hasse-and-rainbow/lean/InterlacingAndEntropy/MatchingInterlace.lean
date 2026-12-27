module
public import InterlacingAndEntropy.MatchingAngles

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
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) {S : Finset V} {v : V}

theorem monic_degree {R : Type} [CommRing R] [IsDomain R] (S : Finset V) :
    (poly (R := R) G S).Monic ∧ (poly (R := R) G S).natDegree = S.card := by
  have ht (n k : ℕ) : (term (X : R[X]) n k).natDegree = n - 2*k := by
    simp [term,natDegree_mul]
  have hd : (poly (R := R) G S).natDegree ≤ S.card := by
    unfold poly value
    apply natDegree_sum_le_of_forall_le
    intro M _
    rw [ht]
    omega
  have hc : (poly (R := R) G S).coeff S.card = 1 := by
    unfold poly value
    rw [finsetSum_coeff,sum_eq_single (∅ : Finset (Finset V))]
    · simp [term]
    · intro M hm hne
      apply coeff_eq_zero_of_natDegree_lt
      rw [ht]
      have hsize := size_le hm
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    · simp [mem_matchings]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (one_ne_zero ∘ hc.symm.trans)⟩

theorem roots_card (S : Finset V) : (poly (R := ℂ) G S).roots.card = S.card :=
  (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (monic_degree G S).2

theorem roots_real (S : Finset V) :
    ∀ r ∈ (poly (R := ℂ) G S).roots, r.im = 0 := by
  intro r hr
  exact real_roots G ((mem_roots (monic_degree G S).1.ne_zero).mp hr)

/-- Weak vertex-deletion interlacing, in root-count form. For each real
cut the smaller graph has either as many roots above it as the larger
graph or exactly one fewer. Repeated roots are counted separately. -/
theorem vertex_interlacing (hv : v ∈ S) (x : ℝ) :
    let a := above (poly G S).roots x
    let b := above (poly G (S.erase v)).roots x
    b ≤ a ∧ a ≤ b + 1 := by
  apply interlace_of_upper (monic_degree G S).1 (monic_degree G (S.erase v)).1
    (roots_real G S) (roots_real G _)
  · rw [roots_card,roots_card,card_erase_add_one hv]
  · intro z hz
    rw [eval_poly,eval_poly]
    exact hz.trans_le ((upper G hz S).2 v hv)

end InterlacingAndEntropy.Matching
