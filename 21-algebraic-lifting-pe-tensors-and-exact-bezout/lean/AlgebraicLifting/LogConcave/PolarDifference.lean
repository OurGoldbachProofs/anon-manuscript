import AlgebraicLifting.LogConcave.PolarCorner
import AlgebraicLifting.LogConcave.FacetPolarization

/-! Alternating differences telescope along each edge. In the support
chamber the difference of top order is independent of the base point,
first for edges in the cone and then for arbitrary signed directions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Polar

open MeasureTheory Function Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

variable {D : Chamber n ρ} {h k : ρ → ℝ}
variable {v w : Fin (n+1) → ρ → ℝ}


def alt {m : ℕ} (f : Finset (Fin m) → ℝ) :=
  ∑ s ∈ (univ : Finset (Fin m)).powerset, (-1 : ℝ) ^ (m-s.card) * f s

theorem split_alt {m : ℕ} (f : Finset (Fin m) → ℝ) (j : Fin m) :
    alt f = ∑ s ∈ (univ.erase j).powerset,
      (-1 : ℝ) ^ (m-(s.card+1)) * (f (insert j s) - f s) := by
  unfold alt
  conv => lhs; rw [← insert_erase (mem_univ j),sum_powerset_insert (notMem_erase j univ),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have ha := mem_powerset.mp hs
  have hj : j ∉ s := fun h => (notMem_erase j univ) (ha h)
  have hc := card_le_card ha
  rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin] at hc
  have hm := j.isLt
  rw [card_insert_of_notMem hj,show m-s.card = m-(s.card+1)+1 by omega,pow_succ]
  ring

theorem alt_zero {m : ℕ} (f : Finset (Fin m) → ℝ) (j : Fin m)
    (h : ∀ s, j ∉ s → f (insert j s) = f s) : alt f = 0 := by
  rw [split_alt f j]
  exact sum_eq_zero fun s hs => by
    rw [h s (fun hi => (notMem_erase j univ) (mem_powerset.mp hs hi)),sub_self,mul_zero]

def delta (D : Chamber n ρ) (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ) :=
  alt fun s => volume.real (D.K (corner h v s))

theorem delta_add (D : Chamber n ρ) (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    (j : Fin (n+1)) (x y : ρ → ℝ) :
    delta D h (update v j (x+y)) = delta D h (update v j x) +
      delta D (h+x) (update v j y) := by
  unfold delta
  rw [split_alt _ j,split_alt _ j,split_alt _ j,← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have hj : j ∉ s := fun hi => (notMem_erase j univ) (mem_powerset.mp hs hi)
  simp only [corner_insert _ _ hj,corner_update _ _ hj,corner_shift,add_assoc]
  ring

theorem delta_cone (hh : h ∈ D.C) (hv : ∀ j, v j ∈ D.C) :
    delta D h v = mixedVolume (fun j => D.K (v j)) := by
  rw [← offset_eq _ (fun j => D.body (hv j)) (D.body hh),delta,alt,offset,Fintype.card_fin]
  apply sum_congr rfl
  intro s _
  rw [corner,(Chamber.sum_with hh hv s).2]

theorem delta_independent (hc : D.C.Nonempty)
    (hh : Good D h v) (hk : Good D k v) : delta D h v = delta D k v := by
  revert h k
  apply extend hc (fun v => ∀ {h k}, Good D h v → Good D k v → delta D h v = delta D k v)
  · intro v hv h k hh hk
    rw [delta_cone hh.base hv,delta_cone hk.base hv]
  intro v j y hy _ h₁ h₂ h k hh hk
  have h' := hh.raise j hy
  have k' := hk.raise j hy
  have e := h₁ h' k'
  have e' := h₂ (good_tail (by rwa [update_eq_self]) h') (good_tail (by rwa [update_eq_self]) k')
  rw [delta_add,delta_add,update_eq_self,e'] at e
  exact add_right_cancel e

theorem delta_perm (D : Chamber n ρ) (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    (σ : Equiv.Perm (Fin (n+1))) :
    delta D h (fun j => v (σ j)) = delta D h v := by
  unfold delta alt corner
  have he : univ.image σ = univ := by ext i; simp
  conv => rhs; rw [← he,powerset_image,sum_image (image_injective σ.injective).injOn]
  exact sum_congr rfl fun s _ => by
    dsimp only
    rw [card_image_of_injective _ σ.injective,sum_image σ.injective.injOn]

theorem region_shift (D : Chamber n ρ) (h : ρ → ℝ) (x : Fin (n+1) → ℝ) :
    D.K (h + fun i => D.L i x) = {x} + D.K h := by
  ext y
  constructor
  · intro hy
    refine Set.mem_add.mpr ⟨x,rfl,y-x,fun i => ?_,add_sub_cancel _ _⟩
    rw [map_sub]
    exact sub_le_iff_le_add.mpr (hy i)
  intro hy
  obtain ⟨_,rfl,z,hz,rfl⟩ := Set.mem_add.mp hy
  intro i
  rw [Pi.add_apply,map_add,add_comm]
  exact add_le_add_left (hz i) _

theorem delta_translate (D : Chamber n ρ) (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    (j : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    delta D h (update v j (fun i => D.L i x)) = 0 := by
  apply alt_zero _ j
  intro s hs
  rw [corner_insert _ _ hs,corner_update _ _ hs,region_shift,translate_volume]

end AlgebraicLifting.LogConcave.Polar
