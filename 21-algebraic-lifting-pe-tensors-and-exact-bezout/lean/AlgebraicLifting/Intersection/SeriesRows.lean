import AlgebraicLifting.Intersection.SeriesSpecialization
import AlgebraicLifting.MixedVolume.Hilbert

/-! # Filter-regular rows with prescribed reduction
Over a finite field one still has infinitely many distinct powers of the
uniformizer. Each of them vanishes in the closed fiber. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial Filter Finset MixedVolume

variable {K ι : Type} [Field K] [Fintype ι]

def genericRow (p : MvPolynomial ι (PowerSeries K)) :=
  MvPolynomial.map (extendSeries K) p

theorem distinct_powers (K : Type) [Field K] :
    Function.Injective (fun n : ℕ => extendSeries K (PowerSeries.X ^ (n+1))) := by
  intro m n h
  have hinj : Function.Injective (extendSeries K) := IsFractionRing.injective _ _
  have he := congrArg PowerSeries.order (hinj h)
  simpa only [PowerSeries.order_X_pow, Nat.cast_inj, Nat.add_right_cancel_iff] using he

theorem choose_series (P : MixedVolume.Poly ι) (f : MvPolynomial ι K) (hf : f ∈ slice K P.body)
    (T : Finset (Submodule (GenericField K) (MvPolynomial ι (GenericField K))))
    (hT : ∀ D ∈ T, ∃ v ∈ P.verts, atom (GenericField K) v ∉ D) :
    ∃ F : MvPolynomial ι (PowerSeries K), MvPolynomial.map PowerSeries.constantCoeff F = f ∧
      genericRow F ∈ slice (GenericField K) P.body ∧ ∀ D ∈ T, genericRow F ∉ D := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨MvPolynomial.map PowerSeries.C f, ?_, ?_, by simp⟩
    · rw [MvPolynomial.map_map, show (PowerSeries.constantCoeff.comp PowerSeries.C : K →+* K) =
        RingHom.id K by ext; simp, MvPolynomial.map_id]
    rw [genericRow, MvPolynomial.map_map]
    exact map_slice _ hf
  | @insert D T _ ih =>
    obtain ⟨v, hv, hD⟩ := hT D (mem_insert_self _ _)
    obtain ⟨g, hg, hs, h⟩ := ih fun E he => hT E (mem_insert_of_mem he)
    let a := atom (GenericField K) v
    have H : ∀ᶠ n : ℕ in cofinite, ∀ E ∈ insert D T,
        genericRow g + extendSeries K (PowerSeries.X ^ (n+1)) • a ∉ E := by
      apply (eventually_all_finset _).mpr
      intro E he
      apply line_avoid E _ a _ (distinct_powers K)
      rcases mem_insert.mp he with rfl | he
      · exact Or.inr hD
      exact Or.inl (h E he)
    obtain ⟨n, hn⟩ := H.exists
    let F := g + monomial (Finsupp.equivFunOnFinite.symm v) (PowerSeries.X ^ (n+1))
    have eq : genericRow F = genericRow g + extendSeries K (PowerSeries.X ^ (n+1)) • a := by
      simp only [genericRow, F, map_add, map_monomial, a, atom, Core.term, smul_monomial,
        smul_eq_mul, mul_one]
    refine ⟨F, ?_, ?_, fun E he => by rw [eq]; exact hn E he⟩
    · simp [F, map_monomial, hg]
    rw [eq]
    exact (MixedVolume.slice (GenericField K) P.body).add_mem hs ((MixedVolume.slice (GenericField K) P.body).smul_mem _ (atom_mem _ (hull_mem hv)))

variable {P : ι → MixedVolume.Poly ι} {B : Set (ι → ℝ)}

theorem regular_series (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    {J : Family ι (GenericField K)} (hj : Stable P J) (hle : J ≤ space (GenericField K) P B)
    (i : ι) (f : MvPolynomial ι K) (hf : f ∈ slice K (P i).body) :
    ∃ F : MvPolynomial ι (PowerSeries K), MvPolynomial.map PowerSeries.constantCoeff F = f ∧
      genericRow F ∈ slice (GenericField K) (P i).body ∧
      FilterRegular (space (GenericField K) P B) J i (genericRow F) := by
  obtain ⟨T, hT, h⟩ := generic_row hc hb hj hle i
  obtain ⟨F, he, hs, ha⟩ := choose_series (P i) f hf T hT
  exact ⟨F, he, hs, h _ hs ha⟩

end AlgebraicLifting.Intersection
