import AlgebraicLifting.LogConcave.PolarCorner
import AlgebraicLifting.LogConcave.LogConcavity
import AlgebraicLifting.LogConcave.FacetFormula

/-! Restricting one slot to a support coordinate gives the polarized
facet volume, with a fixed positive change-of-coordinates factor. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.ChamberPolar

open MeasureTheory Function Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

variable [DecidableEq ρ] [Fintype ρ] {D : Chamber n ρ}


theorem facet_representation (p : ChamberPolar D) (hc : D.C.Nonempty) (i : ρ) :
    ∃ e : FacetCoordinates n, (∀ t y, D.L i (e (t,y)) = t) ∧
      ∀ g : Fin n → ρ → ℝ, (∀ j, g j ∈ D.C) →
        p.T (Fin.cons (Pi.single i 1) g) =
          facetFactor e * mixedVolume (fun j => face D e i (g j)) := by
  choose e he using fun i => exists_facetCoordinates (D.L i) (D.nonzero hc i)
  refine ⟨e i,he i,?_⟩
  intro g hg
  have ha (h : ρ → ℝ) (hh : h ∈ D.C) : p.T (Fin.cons h g) =
      ∑ j, h j * (facetFactor (e j) * mixedVolume (fun k => face D (e j) j (g k))) := by
    rw [p.agrees _ (cons_in hh hg),cons_map]
    exact Facet.assemble hg hh he
  obtain ⟨y,hy,h'⟩ := Polar.compensate hc (Pi.single i 1)
  have hadd := p.T.map_update_add (Fin.cons y g) 0 (Pi.single i 1) y
  simp only [Fin.update_cons_zero,ha y hy,ha _ h',Pi.add_apply,add_mul,sum_add_distrib] at hadd
  rw [add_left_inj] at hadd
  rw [← hadd,sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,zero_mul]
  simp

omit [DecidableEq ρ] in
theorem facet_family {i : ρ} {e : FacetCoordinates n} (he : ∀ t y, D.L i (e (t,y)) = t) :
    LinearBodies D.C (face D e i) :=
  ⟨fun _ h => (Facet.body he h).1,fun _ h => (Facet.body he h).2,
   fun _ _ h k => Facet.add he h k,fun _ _ h t => Facet.scale h t⟩

theorem facet_af {D : Chamber (n+2) ρ} (p : ChamberPolar D) (i : ρ)
    {X Y : ρ → ℝ} {F : Fin n → ρ → ℝ}
    (hX : X ∈ D.C) (hY : Y ∈ D.C) (hF : ∀ j, F j ∈ D.C) :
    0 < p.T (Fin.cons (Pi.single i 1) (Fin.cons X (Fin.cons X F))) ∧
    p.T (Fin.cons (Pi.single i 1) (Fin.cons X (Fin.cons X F))) *
      p.T (Fin.cons (Pi.single i 1) (Fin.cons Y (Fin.cons Y F))) ≤
    p.T (Fin.cons (Pi.single i 1) (Fin.cons X (Fin.cons Y F))) ^ 2 := by
  obtain ⟨e,he,h⟩ := p.facet_representation ⟨X,hX⟩ i
  have a := facet_family he
  rw [h _ (cons_in hX (cons_in hX hF)),h _ (cons_in hY (cons_in hY hF)),
      h _ (cons_in hX (cons_in hY hF))]
  refine ⟨mul_pos (facetFactor_pos _) (a.positive ⟨X,hX⟩ _ (cons_in hX (cons_in hX hF))),?_⟩
  simp only [cons_map]
  rw [mul_pow,mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left (mixed_alexandrov_fenchel
    (fun j => a.body _ (hF j)) (a.body _ hX) (a.body _ hY)) (sq_nonneg _)

end AlgebraicLifting.LogConcave.ChamberPolar
