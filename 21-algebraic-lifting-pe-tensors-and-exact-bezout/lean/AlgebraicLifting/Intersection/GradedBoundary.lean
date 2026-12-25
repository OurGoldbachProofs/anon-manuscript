import AlgebraicLifting.Intersection.GradedCenter
import AlgebraicLifting.Intersection.GradedSurjection
import AlgebraicLifting.Intersection.FaceValuation
import AlgebraicLifting.Intersection.QuotientStability

/-! # Absence of boundary primes and saturation in high multidegrees -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume

variable {β ι K : Type} [Fintype β] [Fintype ι] [Field K] [IsAlgClosed K]
    {P : β → MixedVolume.Poly ι} {e : ι → β} {f : ι → MvPolynomial ι K}

theorem torus_of_chart {L : Type} [Field L] [Algebra K L]
    (φ : Ambient β ι K →ₐ[K] L) (hφ : Function.Injective φ)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P (e i)).body)
    (hc : BernsteinCondition (fun i => P (e i)) f) : OpenTorus hs := by
  intro M hm hr hver
  obtain ⟨A, ht, hle, hmem⟩ := chart_center P M φ hφ
  let z (j : β) := φ (X j)
  let x := coord φ
  have hz (j) : z j ≠ 0 := (map_ne_zero_iff φ hφ).mpr (X_ne_zero j)
  have hx (i) : x i ≠ 0 :=
    (map_ne_zero_iff φ hφ).mpr ((map_ne_zero_iff C (C_injective β (MvPolynomial ι K))).mpr (X_ne_zero i))
  have h1 (j : β) (u : ι → ℕ) (hu : embed u ∈ (P j).body) :
      A.valuation (z j * ∏ i, x i ^ u i) ≤ 1 := by
    rw [← chart_atom P φ j hu]
    exact hle _
  have h2 (j : β) : ∃ v ∈ (P j).verts, A.valuation (z j * ∏ i, x i ^ v i) = 1 := by
    obtain ⟨v,hv⟩ := hver j
    have h := hull_mem v.property
    refine ⟨v.val,v.property,le_antisymm (h1 j _ h) (le_of_not_gt ?_)⟩
    rw [← chart_atom P φ j h]
    exact fun h' => hv ((hmem _).mpr h')
  have h3 (i : ι) : A.valuation (z (e i) * aeval x (f i)) < 1 := by
    rw [← chart_row P φ (e i) (hs i)]
    exact (hmem _).mp (hr (Set.mem_range_self i))
  have hu := hc.valuation_units hs A (z ∘ e) x (fun i => hz (e i)) hx
    (fun i => h1 (e i)) (fun i => h2 (e i)) h3
  have eq (j : β) (u : ι → ℕ) : A.valuation (z j * ∏ i, x i ^ u i) = A.valuation (z j) := by
    simp only [map_mul, map_prod, map_pow, hu, one_pow, Finset.prod_const_one, mul_one]
  intro j v hv
  obtain ⟨u,_,hu⟩ := h2 j
  have h := (hmem _).mp hv
  rw [ray, chart_atom P φ j (hull_mem v.property)] at h
  exact (ne_of_lt h) ((eq j v.val).trans ((eq j u).symm.trans hu))

theorem torus_of_faces (hs : ∀ i, f i ∈ MixedVolume.slice K (P (e i)).body)
    (hc : BernsteinCondition (fun i => P (e i)) f) : OpenTorus hs := by
  let R := Ambient β ι K
  let L := FractionRing R
  exact torus_of_chart (IsScalarTower.toAlgHom K R L) (IsFractionRing.injective _ _) hs hc

theorem vertex_injective (hs : ∀ i, f i ∈ MixedVolume.slice K (P (e i)).body)
    (hc : BernsteinCondition (fun i => P (e i)) f) :
    ∃ a : β →₀ ℕ, ∀ j, ∀ v : (P j).verts, ∀ n ≥ a, ∀ p ∈ piece P K n,
      atom K v.val * p ∈ relations P e f (n+step j) → p ∈ relations P e f n := by
  let _ : ∀ j, Nonempty (P j).verts := fun j => (P j).ne.to_subtype
  exact eventual_injective (piece P K) (relations P e f)
    (fun j (v : (P j).verts) => atom K v.val) (finite_piece P K) (relations_le hs)
    (fun j v _ _ hp => push_in_piece P (j := j) (atom_mem _ (hull_mem v.property)) hp)
    (fun j v => push_relation P e f (j := j) (atom_mem _ (hull_mem v.property)))
    (vertex_surjective (torus_of_faces hs hc))

end AlgebraicLifting.Intersection.Graded
