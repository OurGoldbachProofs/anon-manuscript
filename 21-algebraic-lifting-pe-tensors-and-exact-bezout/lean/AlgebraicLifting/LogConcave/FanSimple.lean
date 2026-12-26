import AlgebraicLifting.LogConcave.FanVertex

/-! Exact coincidence of normal fans, and simplicity proved from openness of the chamber. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

variable {D : Chamber n ρ} {h k : ρ → ℝ} {x y : V n}

def normalCone (P : Set (V n)) (x : V n) := {u : U n | ∀ w ∈ P, u w ≤ u x}

theorem tight_iff_normal (hh : h ∈ D.C) (hx : x ∈ D.K h) (i : ρ) :
    i ∈ active D.L h x ↔ D.L i ∈ normalCone (D.K h) x := by
  constructor
  · intro hi z hz
    exact (hz i).trans (Eq.ge hi)
  intro hi
  obtain ⟨p,hp,hp'⟩ := D.facet hh i
  have hm : p ∈ D.K h := by
    intro j
    by_cases he : j = i
    · exact he ▸ hp.le
    exact (hp' _ he).le
  exact le_antisymm (hx i) (hp.ge.trans (hi p hm))

theorem shrink (hh : h ∈ D.C) (k : ρ → ℝ) :
    ∃ t : ℝ, 0 < t ∧ h - t • k ∈ D.C := by
  have hc : Continuous (fun t : ℝ => h - t • k) := by fun_prop
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), h - t • k ∈ D.C :=
    hc.continuousWithinAt.preimage_mem_nhdsWithin (D.isOpen.mem_nhds (by simpa))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hn).exists

/-- A common summand inherits every maximizing direction of the original point. -/
theorem normal_inclusion (hh : h ∈ D.C) (hk : k ∈ D.C) (hx : x ∈ D.K h) :
    ∃ y ∈ D.K k, normalCone (D.K h) x ⊆ normalCone (D.K k) y := by
  obtain ⟨t,ht,hr⟩ := shrink hh k
  have he : D.K (h - t • k) + t • D.K k = D.K h := by
    rw [← D.scale_eq hk ht,← D.sum_eq hr (D.scale hk ht),sub_add_cancel]
  obtain ⟨p,hp,q,hq,hpq⟩ := Set.mem_add.mp (he.symm ▸ hx : x ∈ D.K (h - t • k) + t • D.K k)
  obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hq
  refine ⟨y,hy,fun u hu z hz => ?_⟩
  have h := hu (p + t • z) (by rw [← he]; exact Set.add_mem_add hp (Set.smul_mem_smul_set hz))
  rw [← hpq,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact le_of_mul_le_mul_left ((add_le_add_iff_left _).mp h) ht

/-- Exact matching of all normal cones, including the lower-dimensional ones. -/
theorem strong_isomorphism (hh : h ∈ D.C) (hk : k ∈ D.C) (hx : x ∈ D.K h) :
    ∃ y ∈ D.K k, normalCone (D.K h) x = normalCone (D.K k) y ∧
      active D.L h x = active D.L k y := by
  obtain ⟨t,ht,hr⟩ := shrink hk h
  have he : D.K (k - t • h) + t • D.K h = D.K k := by
    rw [← D.scale_eq hh ht,← D.sum_eq hr (D.scale hh ht),sub_add_cancel]
  obtain ⟨p,hp,hn⟩ := normal_inclusion hh hr hx
  have hm (z) (hz : z ∈ D.K h) : p + t • z ∈ D.K k := by
    rw [← he]
    exact Set.add_mem_add hp (Set.smul_mem_smul_set hz)
  have hu : normalCone (D.K h) x = normalCone (D.K k) (p + t • x) := by
    ext u
    constructor
    · intro h w hw
      rw [← he] at hw
      obtain ⟨a,ha,b,hb,rfl⟩ := hw
      obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hb
      rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_le_add (hn h _ ha) (mul_le_mul_of_nonneg_left (h z hz) ht.le)
    intro h z hz
    have h' := h _ (hm z hz)
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h'
    exact le_of_mul_le_mul_left ((add_le_add_iff_left _).mp h') ht
  refine ⟨_,hm _ hx,hu,?_⟩
  ext i
  rw [tight_iff_normal hh hx,tight_iff_normal hk (hm _ hx),hu]

/-- Openness makes the active row map surjective even at a nonvertex. -/
theorem independent_active (hh : h ∈ D.C) (hx : x ∈ D.K h) :
    Surjective (system D.L (active D.L h x)) := by
  intro a
  let A := active D.L h x
  let b : ρ → ℝ := extend (Subtype.val : A → ρ) a 0
  obtain ⟨t,ht,hr⟩ := shrink hh b
  obtain ⟨z,_,_,hz⟩ := strong_isomorphism hh hr hx
  refine ⟨t⁻¹ • (x - z),?_⟩
  funext j
  have h₁ : D.L j x = h j := j.property
  have h₂ : D.L j z = (h - t • b) j :=
    (show j.val ∈ active D.L (h - t • b) z from by rw [← hz]; exact j.property)
  have hb : b j = a j := Subtype.val_injective.extend_apply _ _ _
  change D.L j (t⁻¹ • (x-z)) = a j
  rw [map_smul,map_sub,h₁,h₂,Pi.sub_apply,Pi.smul_apply,sub_sub_cancel,hb,inv_smul_smul₀ ht.ne']

variable [Fintype ρ]

theorem simple (hh : h ∈ D.C) (hx : x ∈ (D.K h).extremePoints ℝ) :
    Bijective (system D.L (active D.L h x)) :=
  ⟨LinearMap.ker_eq_bot.mp (active_ker hx),independent_active hh hx.1⟩

theorem active_count (hh : h ∈ D.C) (hx : x ∈ (D.K h).extremePoints ℝ) :
    Nat.card (active D.L h x) = n+1 := by
  classical
  have he := (LinearEquiv.ofBijective _ (simple hh hx)).finrank_eq
  simpa [Module.finrank_pi,Nat.card_eq_fintype_card] using he.symm

theorem polytope (hh : h ∈ D.C) :
    ((D.K h).extremePoints ℝ).Finite ∧ convexHull ℝ ((D.K h).extremePoints ℝ) = D.K h := by
  have hf := finite_vertices D.L h
  have hm := closure_convexHull_extremePoints (D.body hh).compact (D.body hh).convex
  rw [(hf.isClosed_convexHull ℝ).closure_eq] at hm
  exact ⟨hf,hm⟩

end AlgebraicLifting.LogConcave.Fan
