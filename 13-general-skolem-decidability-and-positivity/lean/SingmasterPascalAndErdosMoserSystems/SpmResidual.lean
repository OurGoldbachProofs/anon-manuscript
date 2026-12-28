module

public import SingmasterPascalAndErdosMoserSystems.SpmFixedBounds
public import SingmasterPascalAndErdosMoserSystems.SpmEdge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Columns strictly beyond K and strictly below the bulk threshold. -/
noncomputable def residual (e : ℝ) (K t : ℕ) : Finset (ℕ × ℕ) :=
  (edgeFiber e t).filter fun x => K < x.2

theorem short_unique (binary : BinaryHeightInput) (curves : PairHeightInput) (K : ℕ) :
    ∃ T, ∀ t > T, 1 < t → ∀ x ∈ leftFiber t, ∀ y ∈ leftFiber t,
      2 ≤ x.2 → x.2 ≤ K → 2 ≤ y.2 → y.2 ≤ K → x = y := by
  obtain ⟨T,hT⟩ := block_cutoff binary curves K
  refine ⟨T, fun t ht ht' x hx y hy ax bx ay by' => ?_⟩
  obtain ⟨a,b⟩ := (mem_leftFiber ht').mp hx
  obtain ⟨c,d⟩ := (mem_leftFiber ht').mp hy
  rcases lt_trichotomy x.2 y.2 with e | e | e
  · have := hT _ _ _ _ ax e by' b d (a.trans c.symm)
    omega
  · refine Prod.ext (row_unique (k := x.2) (by omega) (by omega) (by omega) ?_) e
    rw [a,e,c]
  · have := hT _ _ _ _ ay e bx d b (c.trans a.symm)
    omega

theorem residual_reduction (bulk : MRSTTBulkBound) (binary : BinaryHeightInput)
    (curves : PairHeightInput) {e : ℝ} (he : 0 < e) (hu : e < 1) (K : ℕ) :
    ∃ T, ∀ t > T, 1 < t → N t ≤ 8 + 2*(residual e K t).card := by
  obtain ⟨U,f⟩ := short_unique binary curves K
  obtain ⟨V,g⟩ := reduce_to_edge bulk he hu
  refine ⟨max U V, fun t ht h => ?_⟩
  let A := edgeFiber e t
  let R := residual e K t
  have hR : R ⊆ A := Finset.filter_subset _ _
  have hA : A ⊆ leftFiber t := Finset.filter_subset _ _
  have mem : ∀ x ∈ (A \ R).erase (t,1), x ∈ leftFiber t ∧ 2 ≤ x.2 ∧ x.2 ≤ K := by
    intro x hx
    obtain ⟨ne,b⟩ := Finset.mem_erase.mp hx
    obtain ⟨i,j⟩ := Finset.mem_sdiff.mp b
    have l := hA i
    refine ⟨l,?_,le_of_not_gt fun u => j (Finset.mem_filter.mpr ⟨i,u⟩)⟩
    have := left_bounds h l
    by_contra! ht2
    have e1 : x.2 = 1 := by omega
    have a := ((mem_leftFiber h).mp l).1
    rw [e1, Nat.choose_one_right] at a
    exact ne (Prod.ext a e1)
  have u : ((A \ R).erase (t,1)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b,c⟩ := mem x hx
    obtain ⟨d,i,j⟩ := mem y hy
    exact f t (by omega) h x a y d b c i j
  rw [Finset.card_erase_eq_ite, Finset.card_sdiff_of_subset hR] at u
  have v : N t ≤ 2*A.card + 4 := g t (by omega) h
  change N t ≤ 8 + 2*R.card
  split at u <;> omega

end Spm
