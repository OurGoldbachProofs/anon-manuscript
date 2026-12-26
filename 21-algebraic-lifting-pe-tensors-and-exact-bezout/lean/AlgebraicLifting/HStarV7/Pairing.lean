import AlgebraicLifting.HStarV7.CentralMesh
import AlgebraicLifting.HStarV7.Endpoint

/-! A pair of opposite perturbations about the central ray exchanges
one endpoint in each fundamental box. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open HStar.Cap LogConcave.Fan Filter Topology

variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {w : α → Fin d → ℤ} {o : α} (B : Cap (embedZ ∘ w) o)

theorem central_mark (hc : ∀ i, marked w (w i) ↔ i = o) (x : B.roof) :
    ∃ c : B.marks x.val, (B.tile x).vertices c = w o ∧
      ∀ i, (start B).label x i ↔ i = c := by
  obtain ⟨hx,hn⟩ := (B.mem_roof _).mp x.property
  obtain ⟨i,hi,hi'⟩ := B.roof_interior_row hx hn
  have he := (hc i).mp hi
  subst i
  let c : B.marks x.val := ⟨some o,(B.mem_marks _ _).mpr hi'⟩
  refine ⟨c,rfl,fun j => ?_⟩
  change marked w (w (j.val.getD o)) ↔ _
  rw [hc]
  refine ⟨fun h => Subtype.ext ?_,by rintro rfl; rfl⟩
  exact (mark_is_some B x j).trans (congrArg some h)

theorem reflection_pair (hc : ∀ i, marked w (w i) ↔ i = o) :
    ∃ q r, (start B).direction q ∧ (start B).direction r ∧
      B.downward (tilt (embedZ (w o)) q) ∧
      ∀ x : B.roof, (B.tile x).numerator (-(B.tile x).coord r) =
        (X-1) * chosenPoly (B.tile x) ((start B).label x) q +
          (B.tile x).numerator ((B.tile x).coord q) := by
  classical
  choose c hv hm using central_mark B hc
  let O := vertex (w o)
  have he (x : B.roof) (i) :
      (B.tile x).coord O i = if i = c x then 1 else 0 := by
    rw [show O = vertex ((B.tile x).vertices (c x)) from congrArg vertex (hv x).symm,
      barycentric]
  let D := {q : Space (Fin d) | q ∈ interior (cone (liftMap (embedZ ∘ w))) ∧
    0 < q.1 ∧ B.downward (tilt (embedZ (w o)) q) ∧
    ∀ x : B.roof, 0 < (B.tile x).coord q (c x)}
  have hd : D ∈ 𝓝 O := by
    have hi : O ∈ interior (cone (liftMap (embedZ ∘ w))) := by
      rw [show O = ((1 : ℝ),embedZ (w o)) from rfl,cone_open_slice _ one_pos,one_smul]
      exact B.centre_mem
    have ht : {q : Space (Fin d) | 0 < q.1} ∈ 𝓝 O :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < 1 from one_pos)
    have hc' : ∀ᶠ p in 𝓝 O, ∀ x : B.roof, 0 < (B.tile x).coord p (c x) := by
      apply eventually_all.mpr
      intro x
      have h := (continuous_apply (c x)).comp
        (B.tile x).coord.toLinearMap.continuous_of_finiteDimensional
      exact (h.tendsto O).eventually (lt_mem_nhds (show 0 < (B.tile x).coord O (c x) by
        rw [he,ite_eq_left rfl]; exact one_pos))
    filter_upwards [isOpen_interior.mem_nhds hi,ht,B.bottom_open,hc'] with p hp hp' hb h'
    exact ⟨hp,hp',hb,h'⟩
  have hmirror : Tendsto (fun q => O + O - q) (𝓝 O) (𝓝 O) := by
    have h : Continuous (fun q => O + O - q) := by fun_prop
    simpa using h.tendsto O
  obtain ⟨q,hq,hg⟩ := (start B).perturb (D ∩ ((fun q => O + O - q) ⁻¹' D))
    ⟨O,mem_interior_iff_mem_nhds.mpr (inter_mem hd (hmirror hd))⟩
  obtain ⟨⟨hq₁,hq₂,hq₃,hq₄⟩,hr₁,hr₂,_,hr₄⟩ := interior_subset hq
  let r := O + O - q
  have hs (x : B.roof) (i) (hi : i ≠ c x) :
      (B.tile x).coord r i = -(B.tile x).coord q i := by
    simp [r,he,hi]
  have hg' : (start B).generic r := by
    intro x i
    change (B.tile x).coord r i ≠ 0
    by_cases hi : i = c x
    · subst i
      exact (hr₄ x).ne'
    rw [hs x i hi]
    exact neg_ne_zero.mpr (hg x i)
  refine ⟨q,r,⟨hq₁,hq₂,hg⟩,⟨hr₁,hr₂,hg'⟩,hq₃,fun x =>
    endpoint_swap _ _ _ _ (c x) (hm x) (hq₄ x) (hr₄ x) (hg x) (hg' x) ?_⟩
  intro i hi
  rw [hs x i hi,neg_lt_zero]

theorem selected_reversal (hc : ∀ i, marked w (w i) ↔ i = o) :
    ∃ q, (start B).direction q ∧ B.downward (tilt (embedZ (w o)) q) ∧
      ∀ i ≤ d+1, ((X-1) * (start B).selected q + hStar (poly w)).coeff i =
        (hStar (poly w)).coeff (d+1-i) := by
  obtain ⟨q,r,hq,hr,hd,he⟩ := reflection_pair B hc
  have hs : (X-1) * (start B).selected q + hStar (poly w) =
      ∑ x : B.roof, (B.tile x).numerator (-(B.tile x).coord r) := by
    rw [(start B).mesh_numerator B.centre_mem hq,Mesh.selected,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun x _ => (he x).symm
  refine ⟨q,hq,hd,fun i hi => ?_⟩
  rw [hs,(start B).mesh_numerator B.centre_mem hr,finsetSum_coeff,finsetSum_coeff]
  refine sum_congr rfl fun x _ => ?_
  have h := box_reversal (B.tile x) ((B.tile x).coord r)
    (show i ≤ Fintype.card (Fin d)+1 by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h
  exact h

end AlgebraicLifting.HStarV7
