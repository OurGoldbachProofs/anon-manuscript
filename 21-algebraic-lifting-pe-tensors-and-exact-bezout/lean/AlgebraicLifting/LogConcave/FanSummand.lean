import AlgebraicLifting.LogConcave.FanCone

/-! The closure of the regular cone contains the support vectors of all Minkowski summands. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

variable {L : ρ → U n} {s k : ρ → ℝ} {P Q : Set (V n)}

structure Supports (L : ρ → U n) (P : Set (V n)) (k : ρ → ℝ) : Prop where
  le : P ⊆ region L k
  touch : ∀ j, ∃ p ∈ P, L j p = k j

theorem supports_exists (L : ρ → U n) (hp : Body P) : ∃ k, Supports L P k := by
  choose v hv hm using fun i => hp.compact.exists_isMaxOn hp.ne
    (L i).continuous_of_finiteDimensional.continuousOn
  exact ⟨fun i => L i (v i), fun _ hx i => hm i hx, fun i => ⟨v i,hv i,rfl⟩⟩

variable [Fintype ρ]

/-- A vertex retained from the reference intersection decomposes into
maximizers of all its active rows on every Minkowski summand. -/
theorem Regular.summand_vertex (hs : Regular L s) (hw : region L 1 = P + Q)
    (hk : Supports L P k) {A : Set ρ} (ha : A ∈ corners L s) :
    candidate L A k ∈ P := by
  obtain ⟨x,hx,rfl⟩ := ha
  have hy := hs.persists (active L s x) (by rw [candidate_self hx]; exact hx.1)
  rw [hw] at hy
  obtain ⟨p,hp,q,hq,hpq⟩ := hy
  suffices candidate L (active L s x) k = p by rwa [this]
  apply candidate_exact hx
  intro i hi
  obtain ⟨u,hu,he⟩ := hk.touch i
  have ha : u + q ∈ region L 1 := hw ▸ Set.add_mem_add hu hq
  have hv := hs.active_eq hx 1 i hi
  rw [← hpq,map_add] at hv
  have hz := ha i
  rw [map_add,he,← hv] at hz
  exact le_antisymm (hk.le hp i) ((add_le_add_iff_right _).mp hz)

theorem Regular.summand_mem (hs : Regular L s) (hw : region L 1 = P + Q)
    (hk : Supports L P k) (hz : 0 ∈ P) {t : ℝ} (ht : 0 < t) : k + t • s ∈ cone L s := by
  have h := cone_scale hs.mem ht
  refine ⟨fun i => add_pos_of_nonneg_of_pos ?_ (h.1 i),fun A ha i hi => ?_⟩
  · simpa using hk.le hz i
  rw [map_add]
  apply add_pos_of_nonneg_of_pos _ (h.2 _ ha _ hi)
  exact sub_nonneg.mpr (hk.le (hs.summand_vertex hw hk ha) i)

theorem Regular.summand_eq (hs : Regular L s) (hc : IsCompact (region L 1))
    (hw : region L 1 = P + Q) (hp : Body P) (hk : Supports L P k) {t : ℝ} (ht : 0 < t) :
    region L (k + t • s) = P + t • region L s := by
  ext y
  constructor
  · intro hy
    by_contra hn
    have h0 := region_body hs.pos hc
    have hb := hp.add (h0.smul t)
    obtain ⟨u,r,hu,hr⟩ := geometric_hahn_banach_closed_point hb.convex hb.compact.isClosed hn
    obtain ⟨x,hx,hm⟩ := extreme_max h0.compact h0.ne u.toLinearMap
    have ha : active L s x ∈ corners L s := ⟨x,hx,rfl⟩
    have he := hs.transport hx hm _ hy
    rw [map_add (candidate _ _),map_smul (candidate _ _),candidate_self hx] at he
    exact hr.not_ge (he.trans (hu _ (Set.add_mem_add (hs.summand_vertex hw hk ha)
      (Set.smul_mem_smul_set hx.1))).le)
  rintro ⟨p,hp,q,hq,rfl⟩ i
  rw [← region_scale L s ht] at hq
  rw [map_add,Pi.add_apply]
  exact add_le_add (hk.le hp i) (hq i)

theorem regularize_summands {α : Type} (P : α → Set (V n)) (hp : ∀ i, Body (P i))
    (hz : ∀ i, 0 ∈ P i) {W : Set (V n)} (hW : Enclosed W)
    (hw : ∀ i, ∃ Q, W = P i + Q) : Regularization P := by
  obtain ⟨ρ,hρ,L,he,hm⟩ := presentation hW
  have hc : IsCompact (region L 1) := he ▸ hW.body.compact
  obtain ⟨s,hs⟩ := regular_exists hm
  refine ⟨ρ,hρ,hs.chamber hc,region L s,region_body hs.pos hc,fun t ht i => ?_⟩
  obtain ⟨Q,hQ⟩ := hw i
  obtain ⟨k,hk⟩ := supports_exists L (hp i)
  exact ⟨k + t • s,hs.summand_mem (he.trans hQ) hk (hz i) ht,
    hs.summand_eq hc (he.trans hQ) (hp i) hk ht⟩

end AlgebraicLifting.LogConcave.Fan
