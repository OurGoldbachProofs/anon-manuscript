import AlgebraicLifting.Uniqueness.Area

/-! Minkowski uniqueness from a common list of outer normals and the corresponding facet areas. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Supports

variable {n : ℕ} {ρ : Type} [Fintype ρ] {L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ}
variable {e : ρ → FacetCoordinates n} {h k : ρ → ℝ}

theorem comparison (he : adapted L e) (p : Presentation L h) (q : Presentation L k)
    (hk : ∀ i, 0 < k i)
    (areas : ∀ i, volume.real (base L e h i) ≤ volume.real (base L e k i)) :
    term (region L h) (region L k) 1 ≤ volume.real (region L k) := by
  have hmass : mass L e h k ≤ mass L e k k := by
    apply sum_le_sum
    exact fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (areas i) (facetFactor_pos _).le) (hk i).le
  have h' := (upper he p q hk).trans (hmass.trans (lower he q hk))
  rw [variation,variation,term_self q.body] at h'
  exact le_of_mul_le_mul_left h' (by simp; positivity)

theorem volume_le_of_comparison {P Q : Set (Fin (n+1) → ℝ)}
    (hn : 0 < n) (p : Body P) (q : Body Q) (hq : 0 < volume.real Q)
    (h : term P Q 1 ≤ volume.real Q) :
    volume.real P ≤ volume.real Q := by
  have h' := (minkowski_power p q).trans (pow_le_pow_left₀ (term_nonneg p q 1) h _)
  rw [Fintype.card_fin,Nat.add_sub_cancel,pow_succ] at h'
  exact (pow_le_pow_iff_left₀ measureReal_nonneg hq.le hn.ne').mp
    (le_of_mul_le_mul_right h' hq)

/-- Independently centred polyhedra, with no simplicity or common chamber
assumption. Normals may have any fixed nonzero normalization. -/
theorem minkowski_uniqueness (hn : 0 < n) (he : adapted L e)
    (p : Presentation L h) (q : Presentation L k)
    (areas : ∀ i, volume.real (base L e h i) = volume.real (base L e k i)) :
    ∃ v, region L k = region L h + {v} := by
  obtain ⟨a,ha⟩ := p.inside
  obtain ⟨b,hb⟩ := q.inside
  have u := recentre p a
  have v := recentre q b
  have hm (i) : volume.real (base L e (shift L h a) i) =
      volume.real (base L e (shift L k b) i) := by rw [shift_area he,shift_area he,areas]
  have h₁ := comparison he u v (fun i => sub_pos.mpr (hb i)) (fun i => (hm i).le)
  have h₂ := comparison he v u (fun i => sub_pos.mpr (ha i)) (fun i => (hm i).ge)
  have hv := le_antisymm (volume_le_of_comparison hn v.body u.body u.full h₂)
    (volume_le_of_comparison hn u.body v.body v.full h₁)
  obtain ⟨z,hz⟩ := equal_volume_translation u.body v.body u.full v.full hv (h₁.trans_eq hv)
  rw [shift_region,shift_region] at hz
  have e' := congrArg (fun S => ({b} : Set (Fin (n+1) → ℝ)) + S) hz
  rw [← add_assoc,Set.singleton_add_singleton,add_neg_cancel,
    show ({0} : Set (Fin (n+1) → ℝ)) = 0 from rfl,zero_add,
    add_comm ({-a} : Set (Fin (n+1) → ℝ)),add_assoc,Set.singleton_add_singleton,
    add_left_comm,Set.singleton_add_singleton] at e'
  exact ⟨_,e'⟩

end AlgebraicLifting.Uniqueness
