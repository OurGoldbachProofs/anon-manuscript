import AlgebraicLifting.MultiResV8.Scales

/-! The degree of a nonzero minor in one equation is its number of columns from that equation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant Matrix

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical

def weight (i : Option ι) (z : Index τ d) : ℕ := if z.1 = i then 1 else 0

theorem entry_hom (i : Option ι) (r : Rows τ d) (c : Cols τ d) :
    (macaulay (X : Index τ d → CoeffRing τ d) r c).IsWeightedHomogeneous
      (weight i) (if c.1 = i then 1 else 0) := by
  rw [entries]
  apply IsWeightedHomogeneous.sum
  intro e _
  split
  · exact isWeightedHomogeneous_X _ (weight i) ⟨c.1,e⟩
  exact isWeightedHomogeneous_zero _ _ _

theorem minor_hom (i : Option ι) (e : Rows τ d ↪ Cols τ d) :
    (fullMinor e).IsWeightedHomogeneous (weight i)
      (∑ u, if (e u).1 = i then 1 else 0) := by
  rw [fullMinor,det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : ℤ →+* CoeffRing τ d)]
  apply IsWeightedHomogeneous.C_mul
  apply IsWeightedHomogeneous.prod
  intro u _
  exact entry_hom i (σ u) (e u)

theorem minor_degree (i : Option ι) (e : Rows τ d ↪ Cols τ d) (he : fullMinor e ≠ 0) :
    (fullMinor e).weightedTotalDegree (weight i) =
      ∑ u, if (e u).1 = i then 1 else 0 := by
  have h := (minor_hom i e).weighted_total_degree he
  rwa [weightedTotalDegree_coe _ _ he,WithBot.coe_eq_coe] at h

theorem common_degree_bound (i : Option ι) (q : CoeffRing τ d)
    (hq : ∀ e : Rows τ d ↪ Cols τ d, q ∣ fullMinor e) :
    q.weightedTotalDegree (weight i) ≤ intersection τ d i := by
  obtain ⟨e,hn,hh⟩ := minimal_minor (τ := τ) (d := d) (params ι β ℚ) i
  have hn' : fullMinor e ≠ 0 := fun he => hn ((congrArg _ he).trans (map_zero _))
  rw [← minor_degree i e hn'] at hh
  obtain ⟨r,hr⟩ := hq e
  rw [hr,weighted_mul _ (hr ▸ hn')] at hh
  exact (Nat.le_add_right _ _).trans hh

theorem degree_upper (hd : ∀ i j, 0 < d i j) (h : Meets τ d) (i : Option ι) :
    (resultant τ d h).weightedTotalDegree (weight i) ≤ intersection τ d i :=
  common_degree_bound i _ (resultant_dvd_minor hd h)

end AlgebraicLifting.MultiResV8
