import AlgebraicLifting.LogConcave.Slots

/-! Mixed volumes are positive within an open family of full-dimensional bodies.
Every member contains a small positive multiple of any other as a summand. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}


structure LinearBodies (C : Set (ρ → ℝ)) (f : (ρ → ℝ) → Shape n) : Prop where
  body : ∀ x ∈ C, Body (f x)
  pos : ∀ x ∈ C, 0 < volume.real (f x)
  add : ∀ x y, x ∈ C → y ∈ C → f (x+y) = f x + f y
  scale : ∀ x (t : ℝ), x ∈ C → 0 < t → f (t • x) = t • f x

variable {m : ℕ} {D : Chamber m ρ} {f : (ρ → ℝ) → Shape n}

theorem Chamber.family [Fintype ρ] (D : Chamber n ρ) : LinearBodies D.C D.K := by
  refine ⟨fun _ h => D.body h, ?_, fun _ _ hx hy => D.sum_eq hx hy,
    fun _ _ hx ht => D.scale_eq hx ht⟩
  intro h hh
  let S := ⋂ i, {x | D.L i x < h i}
  have ho : IsOpen S := isOpen_iInter_of_finite fun i =>
    isOpen_lt (D.L i).continuous_of_finiteDimensional continuous_const
  have hn : S.Nonempty := ⟨0, Set.mem_iInter.mpr fun i => by
    change D.L i 0 < h i
    rw [map_zero]
    exact D.pos hh i⟩
  have he : S ⊆ D.K h := fun _ hx i => le_of_lt (Set.mem_iInter.mp hx i)
  exact ENNReal.toReal_pos (ne_of_gt ((ho.measure_pos volume hn).trans_le (measure_mono he)))
    (D.body hh).compact.measure_ne_top

theorem LinearBodies.summand (a : LinearBodies D.C f) {x y : ρ → ℝ}
    (hx : x ∈ D.C) (hy : y ∈ D.C) :
    ∃ t : ℝ, 0 < t ∧ ∃ T, Body T ∧ f x = T + t • f y := by
  have hc : Continuous (fun t : ℝ => x - t • y) := by fun_prop
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • y ∈ D.C :=
    hc.continuousWithinAt.preimage_mem_nhdsWithin (D.isOpen.mem_nhds (by simpa))
  obtain ⟨t,ht,ht'⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨t, ht', _, a.body _ ht, by
    rw [← a.scale y t hy ht', ← a.add _ _ ht (D.scale hy ht'), sub_add_cancel]⟩

theorem LinearBodies.positive (a : LinearBodies D.C f) (hne : D.C.Nonempty)
    (v : Fin n → ρ → ℝ) (hv : ∀ i, v i ∈ D.C) : 0 < mixedVolume (fun i => f (v i)) := by
  obtain ⟨y,hy⟩ := hne
  suffices ∀ s : Finset (Fin n), ∀ U : Fin n → Shape n,
      (∀ i, Body (U i)) → (∀ i ∈ s, U i = f (v i)) →
      (∀ i ∉ s, U i = f y) → 0 < mixedVolume U by
    exact this univ _ (fun i => a.body _ (hv i)) (fun _ _ => rfl) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U _ _ h
    have e : U = fun _ => f y := funext fun i => h i (notMem_empty _)
    rw [e, mixedVolume_unmixed _ (a.body _ hy).convex (a.body _ hy).ne]
    exact mul_pos (by positivity) (a.pos _ hy)
  | insert i s hi ih =>
    intro U hU h₁ h₂
    have hp := ih (update U i (f y)) (update_body hU i (a.body _ hy))
      (fun j hj => by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact h₁ _ (mem_insert_of_mem hj))
      (fun j hj => by
        by_cases e : j = i
        · rw [e, update_self]
        rw [update_of_ne e, h₂ _ (by simp [e, hj])])
    obtain ⟨t,ht,T,hT,he⟩ := a.summand (hv i) hy
    have eq : update U i (T + t • f y) = U := by
      rw [← he, ← h₁ i (mem_insert_self _ _), update_eq_self]
    have hv' := add_pos_of_nonneg_of_pos (mixed_nonneg _ (update_body hU i hT)) (mul_pos ht hp)
    rw [← mixed_smul hU i (a.body _ hy) ht.le,
      ← mixed_add hU i hT ((a.body _ hy).smul t), eq] at hv'
    exact hv'

end AlgebraicLifting.LogConcave
