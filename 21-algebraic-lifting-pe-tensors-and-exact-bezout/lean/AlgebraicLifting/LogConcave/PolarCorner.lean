import AlgebraicLifting.LogConcave.Polar

/-! Finite parallelepipeds inside a support chamber. A common base point
exists even when every edge is an arbitrary signed direction. -/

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

def corner (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ) (s : Finset (Fin (n+1))) :=
  h + ∑ j ∈ s, v j

def Good (D : Chamber n ρ) (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ) : Prop :=
  ∀ s, corner h v s ∈ D.C

theorem Good.base (hg : Good D h v) : h ∈ D.C := by
  simpa [corner] using hg ∅

theorem corner_update (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    {j : Fin (n+1)} {s : Finset (Fin (n+1))} (hj : j ∉ s) (x : ρ → ℝ) :
    corner h (update v j x) s = corner h v s := by
  unfold corner
  congr 1
  exact sum_congr rfl fun i hi => update_of_ne (fun e : i = j => hj (e ▸ hi)) _ _

theorem corner_insert (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    {j : Fin (n+1)} {s : Finset (Fin (n+1))} (hj : j ∉ s) (x : ρ → ℝ) :
    corner h (update v j x) (insert j s) = corner h v s + x := by
  rw [show corner h (update v j x) (insert j s) = corner h (update v j x) s + x by
    rw [corner,corner,sum_insert hj,update_self,add_comm x,add_assoc],corner_update _ _ hj]

theorem corner_self (h : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    {j : Fin (n+1)} {s : Finset (Fin (n+1))} (hj : j ∉ s) :
    corner h v (insert j s) = corner h v s + v j := by
  rw [corner,corner,sum_insert hj,add_comm (v j),add_assoc]

theorem corner_shift (h x : ρ → ℝ) (v : Fin (n+1) → ρ → ℝ)
    (s : Finset (Fin (n+1))) : corner (h+x) v s = corner h v s + x := by
  rw [corner,corner,add_right_comm]

theorem Good.shift (hg : Good D h v) (hk : k ∈ D.C) : Good D (h+k) v :=
  fun s => by rw [corner_shift]; exact D.add (hg s) hk

theorem Good.raise (hg : Good D h v) (j : Fin (n+1)) (hk : k ∈ D.C) :
    Good D h (update v j (v j + k)) := by
  intro s
  by_cases hj : j ∈ s
  · have hs := notMem_erase j s
    rw [← insert_erase hj,corner_insert _ _ hs,← add_assoc,← corner_self _ _ hs]
    exact D.add (hg _) hk
  rw [corner_update _ _ hj]
  exact hg _

theorem good_tail {x y : ρ → ℝ} {j : Fin (n+1)} (hx : Good D h (update v j x))
    (hy : Good D h (update v j (x+y))) : Good D (h+x) (update v j y) := by
  intro s
  by_cases hj : j ∈ s
  · have hs := notMem_erase j s
    rw [← insert_erase hj,corner_insert _ _ hs,corner_shift,add_assoc,← corner_insert _ _ hs]
    exact hy _
  rw [corner_update _ _ hj,corner_shift,← corner_insert _ _ hj]
  exact hx _

theorem small (hh : h ∈ D.C) (v : Fin (n+1) → ρ → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Good D h (t • v) := by
  classical
  change ∀ᶠ t in 𝓝 (0:ℝ), ∀ s, corner h (t • v) s ∈ D.C
  refine eventually_all.mpr fun s => ?_
  have hcont : Continuous (fun t : ℝ => corner h (t • v) s) := by
    unfold corner
    fun_prop
  exact hcont.continuousAt.eventually (D.isOpen.mem_nhds (by simpa [corner]))

theorem exists_good (hc : D.C.Nonempty) (v : Fin (n+1) → ρ → ℝ) :
    ∃ h, Good D h v := by
  obtain ⟨h,hh⟩ := hc
  obtain ⟨t,ht,hg⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((small hh v).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t⁻¹ • h,fun s => ?_⟩
  have H := D.scale (hg s) (inv_pos.mpr ht)
  simpa only [corner,smul_add,smul_sum,Pi.smul_apply,inv_smul_smul₀ ht.ne'] using H

theorem compensate (hc : D.C.Nonempty) (x : ρ → ℝ) : ∃ y ∈ D.C, x + y ∈ D.C := by
  obtain ⟨h,hh⟩ := hc
  obtain ⟨t,ht,hc⟩ := Fan.shrink hh (-x)
  have h' := D.scale hc (inv_pos.mpr ht)
  rw [smul_sub,inv_smul_smul₀ ht.ne',sub_neg_eq_add,add_comm] at h'
  exact ⟨_,D.scale hh (inv_pos.mpr ht),h'⟩

/-- Extend an assertion from the cone by moving one argument at a time. -/
theorem extend (hc : D.C.Nonempty) (P : (Fin (n+1) → ρ → ℝ) → Prop)
    (start : ∀ v, (∀ j, v j ∈ D.C) → P v)
    (step : ∀ v j y, y ∈ D.C → v j + y ∈ D.C →
      P (update v j (v j+y)) → P (update v j y) → P v) (v : Fin (n+1) → ρ → ℝ) : P v := by
  suffices ∀ s : Finset (Fin (n+1)), ∀ w, (∀ j, j ∉ s → w j ∈ D.C) → P w by
    exact this univ v (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun w hw => start w (fun j => hw j (notMem_empty _))
  | insert j s hj ih =>
    intro w hw
    have work (y) (hy : y ∈ D.C) : P (update w j y) := by
      apply ih
      intro i hi
      by_cases he : i = j
      · rwa [he,update_self]
      rw [update_of_ne he]
      exact hw i (by simp [he,hi])
    obtain ⟨y,hy,ha⟩ := compensate hc (w j)
    exact step w j y hy ha (work _ ha) (work _ hy)

end AlgebraicLifting.LogConcave.Polar
