import AlgebraicLifting.Intersection.SeriesDifference
import AlgebraicLifting.Intersection.SeriesIndependence

/-! # Rank comparison by specialization of graded relations

Reduction modulo the uniformizer cannot increase the rank of a space
of relations. This gives a lower bound on the quotient dimension
without regularity assumptions on the original rows.
-/

noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset Module

variable {ι K : Type} [Field K]

/-- Specializations of the integral members of a generic subspace. -/
def reduction (J : Submodule (GenericField K) (MvPolynomial ι (GenericField K))) :
    Submodule K (MvPolynomial ι K) where
  carrier := {p | ∃ v : MvPolynomial ι (PowerSeries K),
    genericRow v ∈ J ∧ MvPolynomial.map PowerSeries.constantCoeff v = p}
  add_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨v+w, by rw [genericRow,map_add]; exact J.add_mem hv hw, map_add ..⟩
  zero_mem' := ⟨0,by rw [genericRow,map_zero]; exact J.zero_mem,map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨v,hv,rfl⟩
    refine ⟨C (PowerSeries.C c) * v,?_,?_⟩
    · rw [genericRow,map_mul,map_C,C_mul']
      exact J.smul_mem _ hv
    rw [map_mul,map_C,PowerSeries.constantCoeff_C,C_mul']

theorem generic_independent {σ : Type} [Fintype σ] (v : σ → MvPolynomial ι (PowerSeries K))
    (h : LinearIndependent K (fun j => MvPolynomial.map PowerSeries.constantCoeff (v j))) :
    LinearIndependent (GenericField K) (fun j => genericRow (v j)) := by
  apply independent_of_constant
  intro c hc
  have hz : (∑ j, C (c j) * v j) = 0 := by
    apply MvPolynomial.map_injective (extendSeries K) (IsFractionRing.injective _ _)
    rw [map_sum,map_zero]
    simp only [map_mul,map_C]
    simp only [C_mul']
    exact hc
  have hh := congrArg (MvPolynomial.map PowerSeries.constantCoeff) hz
  rw [map_sum,map_zero] at hh
  simp only [map_mul,map_C] at hh
  simp only [C_mul'] at hh
  exact Fintype.linearIndependent_iff.mp h (fun j => PowerSeries.constantCoeff (c j)) hh

theorem rank_of_reduction {J : Submodule K (MvPolynomial ι K)}
    {D : Submodule (GenericField K) (MvPolynomial ι (GenericField K))}
    [FiniteDimensional K J] [FiniteDimensional (GenericField K) D] (h : J ≤ reduction D) :
    finrank K J ≤ finrank (GenericField K) D := by
  let b := finBasis K J
  choose v hv he using fun j => show ∃ v : MvPolynomial ι (PowerSeries K),
    genericRow v ∈ D ∧ MvPolynomial.map PowerSeries.constantCoeff v = (b j).val from h (b j).property
  have h₁ : LinearIndependent K (fun j => MvPolynomial.map PowerSeries.constantCoeff (v j)) := by
    simp only [he]
    exact b.linearIndependent.map' J.subtype J.ker_subtype
  let w : Fin (finrank K J) → D := fun j => ⟨_,hv j⟩
  have h₂ : LinearIndependent (GenericField K) w :=
    LinearIndependent.of_comp D.subtype (generic_independent v h₁)
  simpa using h₂.fintype_card_le_finrank

variable [Fintype ι] {P : ι → MixedVolume.Poly ι} {B : Set (ι → ℝ)}

theorem row_specialization {f : ι → MvPolynomial ι K}
    (hf : ∀ i, f i ∈ slice K (P i).body) {F : ι → MvPolynomial ι (PowerSeries K)}
    (he : ∀ i, MvPolynomial.map PowerSeries.constantCoeff (F i) = f i)
    {D : Family ι (GenericField K)}
    (hd : ∀ i n, ∀ p ∈ space (GenericField K) P B n, genericRow (F i) * p ∈ D (n + step i))
    (n : ι →₀ ℕ) :
    (⨆ i, if 0 < n i then (space K P B (n-step i)).map (LinearMap.mulLeft K (f i))
        else ⊥) ≤ space K P B n ⊓ reduction (D n) := by
  apply iSup_le
  intro i
  split
  · next h =>
    rintro _ ⟨p,hp,rfl⟩
    constructor
    · have hs := stable_space K P B i (f i) (hf i) _ _ hp
      rw [pred_step h] at hs
      exact hs
    refine ⟨F i * MvPolynomial.map PowerSeries.C p, ?_, ?_⟩
    · have hm := hd i _ _ (map_slice (extendConstants K) hp)
      rw [pred_step h] at hm
      rw [genericRow,map_mul,MvPolynomial.map_map]
      exact hm
    rw [map_mul,he,MvPolynomial.map_map,PowerSeries.constantCoeff_comp_C,MvPolynomial.map_id]
    rfl
  · exact bot_le

theorem dimension_specialization (hc : IsCompact B) {f : ι → MvPolynomial ι K}
    (hf : ∀ i, f i ∈ slice K (P i).body) {F : ι → MvPolynomial ι (PowerSeries K)}
    (he : ∀ i, MvPolynomial.map PowerSeries.constantCoeff (F i) = f i)
    {D : Family ι (GenericField K)} (hle : D ≤ space (GenericField K) P B)
    (hd : ∀ i n, ∀ p ∈ space (GenericField K) P B n, genericRow (F i) * p ∈ D (n + step i))
    {J : Family ι K} (n : ι →₀ ℕ)
    (hj : J n ≤ ⨆ i, if 0 < n i then
      (space K P B (n-step i)).map (LinearMap.mulLeft K (f i)) else ⊥) :
    dimension (space (GenericField K) P B) D n ≤ dimension (space K P B) J n := by
  have h := hj.trans (row_specialization hf he hd n)
  have := space_finite K P hc n
  have := space_finite (GenericField K) P hc n
  have : FiniteDimensional K (J n) := Submodule.finiteDimensional_of_le (h.trans inf_le_left)
  have : FiniteDimensional (GenericField K) (D n) := Submodule.finiteDimensional_of_le (hle n)
  have hr := rank_of_reduction (h.trans inf_le_right)
  rw [dimension,dimension,space,space,slice_rank,slice_rank]
  exact Nat.sub_le_sub_left hr _

/-- The differences of the lattice counts give a lower bound on the
eventual dimension of any quotient by a subspace of the row relations. -/
theorem hilbert_lower (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (f : ι → MvPolynomial ι K) (hf : ∀ i, f i ∈ slice K (P i).body)
    (J : Family ι K) (hj : ∀ n, J n ≤ ⨆ i, if 0 < n i then
      (space K P B (n-step i)).map (LinearMap.mulLeft K (f i)) else ⊥) :
    ∃ a : ι →₀ ℕ, ∀ n ≥ a,
      diff univ (fun k => (latticeCount (cell P B k) : ℝ)) n ≤
        (dimension (space K P B) J (n + ∑ i, step i) : ℝ) := by
  obtain ⟨F,D,a,he,_,hle,_,hd,eq⟩ := series_difference hc hb f hf univ
  refine ⟨a,fun n hn => ?_⟩
  rw [← eq n hn]
  exact Nat.cast_le.mpr (dimension_specialization hc hf (fun i => he i (mem_univ _))
    hle (fun i => hd i (mem_univ _)) (J := J) _ (hj _))

end AlgebraicLifting.Intersection
