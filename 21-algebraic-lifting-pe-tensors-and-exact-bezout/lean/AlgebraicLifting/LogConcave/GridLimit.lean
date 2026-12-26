import AlgebraicLifting.LogConcave.GridPoly

/-! Simultaneous outer approximations. We center each grid polytope
independently and keep its translation only for the volume comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

namespace Grid

variable {P : Shape n}

def Approx (P : Shape n) (A : ℕ → Shape n) : Prop :=
  Body P ∧ ∀ N : ℕ, FinitePoly (A N) ∧ ∃ v : Fin n → ℝ,
    (N : ℝ) • P ⊆ {v} + A N ∧ {v} + A N ⊆ (N : ℝ) • P + Set.Icc (-1) 1

theorem center (Q : MixedVolume.Poly (Fin n)) :
    ∃ A, FinitePoly A ∧ ∃ x, Q.body = {x} + A := by
  obtain ⟨x,hx⟩ := Q.nonempty
  let S := embed '' (Q.verts : Set (Fin n → ℕ))
  refine ⟨{-x} + Q.body,⟨⟨{-x}+S,(Set.finite_singleton _).add
    (Q.verts.finite_toSet.image _),?_⟩,?_⟩,x,?_⟩
  · rw [convexHull_add,convexHull_singleton]
    rfl
  · exact Set.mem_add.mpr ⟨-x,rfl,x,hx,neg_add_cancel _⟩
  rw [← add_assoc,Set.singleton_add_singleton,add_neg_cancel,
    show ({0} : Shape n) = 0 from rfl,zero_add]

theorem approximate (hp : Body P) : ∃ A, Approx P A := by
  obtain ⟨Q,v,hq⟩ := translated_grid hp
  choose A ha using fun N => center (Q N)
  refine ⟨A,hp,fun N => ?_⟩
  obtain ⟨hf,x,hx⟩ := ha N
  refine ⟨hf,v N+x,?_⟩
  have h := hq N
  rwa [hx,← add_assoc,Set.singleton_add_singleton] at h

theorem sum_translate (v : Fin n → Fin n → ℝ) (A : Fin n → Shape n) (s : Finset (Fin n)) :
    volume.real (∑ j ∈ s, ({v j} + A j)) = volume.real (∑ j ∈ s, A j) := by
  have he : (∑ j ∈ s, ({v j} : Shape n)) = {∑ j ∈ s, v j} := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty]; rfl
    | insert i s hi ih => rw [sum_insert hi,ih,Set.singleton_add_singleton,sum_insert hi]
  rw [sum_add_distrib,he,translate_volume]

variable {F : Fin n → Shape n} {A : ℕ → Fin n → Shape n}

theorem sum_limit (ha : ∀ i, Approx (F i) (fun N => A N i)) (s : Finset (Fin n)) :
    Tendsto (fun N : ℕ => volume.real (∑ i ∈ s, A N i) / (N : ℝ)^n)
      atTop (𝓝 (volume.real (∑ i ∈ s, F i))) := by
  choose v hv using fun N i => ((ha i).2 N).2
  let R := fun N i => {v N i} + A N i
  have hc (N : ℕ) (i) : IsCompact (R N i) :=
    isCompact_singleton.add (((ha i).2 N).1.body.compact)
  have he (N : ℕ) := sum_translate (v N) (A N) s
  simp_rw [← he]
  suffices Tendsto (fun N : ℕ => volume.real (∑ i ∈ s, R N i) / (N : ℝ)^Fintype.card (Fin n))
      atTop (𝓝 (volume.real (∑ i ∈ s, F i))) by simpa only [Fintype.card_fin] using this
  refine envelope_limit (Body.sum F (fun i => (ha i).1) s).compact
    (sum_compact (fun _ : Fin n => Set.Icc (-1 : Fin n → ℝ) 1) (fun _ => isCompact_Icc) s)
    (fun N => ∑ i ∈ s, R N i) (fun N => sum_compact _ (hc N) _) ?_ ?_
  · intro N
    rw [smul_sum]
    exact sum_mono (fun i => (hv N i).1) s
  intro N
  rw [smul_sum,← sum_add_distrib]
  exact sum_mono (fun i => (hv N i).2) s

theorem mixed_limit (ha : ∀ i, Approx (F i) (fun N => A N i)) :
    Tendsto (fun N : ℕ => mixedVolume (A N) / (N : ℝ)^n)
      atTop (𝓝 (mixedVolume F)) := by
  simp only [mixedVolume,sum_div,mul_div_assoc]
  exact tendsto_finsetSum _ (fun s _ => tendsto_const_nhds.mul (sum_limit ha s))

end Grid

end AlgebraicLifting.LogConcave
