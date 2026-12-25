import AlgebraicLifting.Intersection.SeriesRows

/-! # The Hilbert difference with ideal membership -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial Finset MixedVolume

variable {K ι : Type} [Field K] [Fintype ι]
  {P : ι → MixedVolume.Poly ι} {B : Set (ι → ℝ)}

/-- Every graded relation belongs to every ideal containing the chosen rows.
This retains scheme-theoretic information lost by point evaluation. -/
theorem series_difference (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (f : ι → MvPolynomial ι K) (hf : ∀ i, f i ∈ slice K (P i).body) (s : Finset ι) :
    ∃ (F : ι → MvPolynomial ι (PowerSeries K)) (J : Family ι (GenericField K)) (a : ι →₀ ℕ),
      (∀ i ∈ s, MvPolynomial.map PowerSeries.constantCoeff (F i) = f i) ∧
      Stable P J ∧ J ≤ space (GenericField K) P B ∧
      (∀ I : Ideal (MvPolynomial ι (GenericField K)), (∀ i ∈ s, genericRow (F i) ∈ I) →
        ∀ n, ∀ p ∈ J n, p ∈ I) ∧
      (∀ i ∈ s, ∀ n, ∀ p ∈ space (GenericField K) P B n, genericRow (F i) * p ∈ J (n + step i)) ∧
      ∀ n ≥ a, (dimension (space (GenericField K) P B) J (n + ∑ i ∈ s, step i) : ℝ) =
        diff s (fun k => (latticeCount (cell P B k) : ℝ)) n := by
  classical
  let L := GenericField K
  let W := space L P B
  have hw := stable_space L P B
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => ⊥, 0, by simp, ?_, fun _ => bot_le, ?_, by simp, ?_⟩
    · intro i g _ n p hp
      simp_all only [Submodule.mem_bot, mul_zero]
    · intro I _ n p hp
      simp only [Submodule.mem_bot] at hp
      rw [hp]
      exact I.zero_mem
    · intro n _
      rw [sum_empty, add_zero, diff_empty, dimension, space, slice_rank]
      simp
  | @insert i s hi ih =>
    obtain ⟨F, J, a, he, hj, hle, hI, hmul, hd⟩ := ih
    obtain ⟨g, hg, hm, N, hN⟩ := regular_series hc hb hj hle i (f i) (hf i)
    let G := Function.update F i g
    have hs (j) (hj : j ∈ s) : G j = F j :=
      Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    refine ⟨G, addRow W J i (genericRow g), a + Finsupp.single i N, ?_,
      hw.extend hj i _, hw.addRow_le hle hm, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [G] using hg
      rw [hs j hj]
      exact he j hj
    · intro I h n p hp
      have hJ := hI I (fun j hj => by rw [← hs j hj]; exact h j (mem_insert_of_mem hj))
      have hG : genericRow g ∈ I := by simpa [G] using h i (mem_insert_self _ _)
      refine addRow_induction hp (C := fun _ q => q ∈ I) hJ ?_
      intro k q hq r _
      exact I.add_mem (hJ _ _ hq) (I.mul_mem_right _ hG)
    · intro j hj n p hp
      rcases mem_insert.mp hj with rfl | hj
      · rw [show G j = g from Function.update_self ..]
        exact mul_mem_addRow hp
      rw [hs j hj]
      exact le_addRow _ _ _ _ _ (hmul j hj n p hp)
    · intro n hn
      have ha : a ≤ n := le_self_add.trans hn
      let k := n + ∑ j ∈ s, step j
      have hk : N ≤ k i :=
        Finsupp.single_le_iff.mp (le_add_self.trans (hn.trans le_self_add))
      have eq := congrArg (Nat.cast : ℕ → ℝ) (dimension_row hw hj hle (space_finite L P hc)
        hm (hN k hk))
      rw [Nat.cast_add] at eq
      rw [diff_insert hi, ← hd (n+step i) (ha.trans le_self_add), ← hd n ha,
        sum_insert hi, ← add_assoc, add_right_comm n]
      exact eq_sub_of_add_eq eq

end AlgebraicLifting.Intersection
