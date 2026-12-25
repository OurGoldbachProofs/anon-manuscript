import AlgebraicLifting.Intersection.LocalSlices
import AlgebraicLifting.MixedVolume.BlockBounds

/-! # Bernstein and multihomogeneous Bézout with isolated multiplicities
All lengths are dimensions of the actual local intersection algebras.
The ground field is arbitrary and other components are unrestricted. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset MeasureTheory

variable {ι K S : Type} [Fintype ι] [Field K]

theorem multiplicity_family [Fintype S] (P : ι → MixedVolume.Poly ι)
    (f : ι → MvPolynomial ι K) (hs : ∀ i, f i ∈ slice K (P i).body)
    (x : S → ι → K) (hx : Function.Injective x) (hz : ∀ s, IsIsolatedZero f (x s))
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ s i, x s i ≠ 0)) :
    ((∑ s, multiplicity f (x s) : ℕ) : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  classical
  obtain ⟨p, hp⟩ := localInterpolation_basis f x hx hz
  obtain ⟨N, hN⟩ := representatives_bounded p
  let B := blockPoly (fun _ : ι => ()) (fun _ => N)
  have hc : IsCompact B := blockPoly_compact _ _
  have hb : B ⊆ Set.Ici 0 := fun _ ha => ha.1
  have h0 : ∃ u, embed u ∈ B := by
    refine ⟨0, ?_⟩
    rw [show embed (0 : ι → ℕ) = 0 by ext; simp [embed]]
    exact zero_mem_blockPoly _ _
  obtain ⟨F, J, a, he, _, hle, hI, _, hd⟩ := series_difference hc hb f hs univ
  have hm (i : ι) (_ : i ∈ univ) :
      genericRow (F i) ∈ (rowIdeal F).map (MvPolynomial.map (extendSeries K)) := by
    apply Ideal.mem_map_of_mem
    rw [rowIdeal_eq]
    exact Ideal.subset_span (Set.mem_range_self i)
  apply mv_of_diff P B hc h0 a
  intro n hn
  rw [← hd n hn]
  apply Nat.cast_le.mpr
  simpa only [Fintype.card_fin] using local_basis_dimension f x hz p hp F
    (fun i => he i (mem_univ _)) P hc hN h hle (hI _ hm) (n + ∑ i, step i)

/-- A single auxiliary monomial must be invertible at every counted point.
Either the origin condition or the torus condition supplies one. -/
theorem multiplicityBKK (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body)
    (Z : Finset (ι → K)) (hz : ∀ x ∈ Z, IsIsolatedZero f x)
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ x ∈ Z, ∀ i, x i ≠ 0)) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) ≤ mixedVolume (fun i => (P i).body) := by
  rw [← Finset.sum_attach Z (multiplicity f)]
  exact multiplicity_family P f hs (fun x : Z => x.val) Subtype.val_injective
    (fun x => hz _ x.property) (h.imp_right fun ht x => ht _ x.property)

theorem torusMultiplicityBKK (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body) (Z : Finset (ι → K))
    (hz : ∀ x ∈ Z, IsIsolatedZero f x) (ht : ∀ x ∈ Z, ∀ i, x i ≠ 0) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) ≤ mixedVolume (fun i => (P i).body) :=
  multiplicityBKK P f hs Z hz (.inr ht)

theorem affineMultiplicityBKK (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body) (h0 : ∀ i, 0 ∈ (P i).body)
    (Z : Finset (ι → K)) (hz : ∀ x ∈ Z, IsIsolatedZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) ≤ mixedVolume (fun i => (P i).body) :=
  multiplicityBKK P f hs Z hz (.inl h0)

theorem multiplicityKushnirenko (Q : MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K Q.body)
    (Z : Finset (ι → K)) (hz : ∀ x ∈ Z, IsIsolatedZero f x)
    (h : 0 ∈ Q.body ∨ (∀ x ∈ Z, ∀ i, x i ≠ 0)) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) ≤
      (Fintype.card ι).factorial * volume.real Q.body := by
  rw [← mixedVolume_unmixed Q.body Q.conv Q.nonempty]
  exact multiplicityBKK (fun _ => Q) f hs Z hz (h.imp_left fun h0 _ => h0)

theorem multihomMultiplicityBezout {β : Type} [Fintype β] [DecidableEq β]
    (τ : ι → β) (d : ι → β → ℕ) (f : ι → MvPolynomial ι K)
    (hd : ∀ i j, blockDegree τ j (f i) ≤ d i j)
    (Z : Finset (ι → K)) (hz : ∀ x ∈ Z, IsIsolatedZero f x) :
    ∑ x ∈ Z, multiplicity f x ≤ multihomCoeff τ d := by
  classical
  choose V hv he using fun i => blockPoly_hull τ (d i)
  let P (i) : MixedVolume.Poly ι := ⟨V i, ⟨0, hv i⟩⟩
  have hp (i) : (P i).body = blockPoly τ (d i) := (he i).symm
  have hs (i) : f i ∈ slice K (P i).body := by
    rw [hp, ← blockDegree_iff]
    exact hd i
  have h := affineMultiplicityBKK P f hs (fun i => by rw [hp]; exact zero_mem_blockPoly _ _) Z hz
  simp_rw [hp, mixedVolume_blocks] at h
  exact Nat.cast_le.mp h

end AlgebraicLifting.Intersection
