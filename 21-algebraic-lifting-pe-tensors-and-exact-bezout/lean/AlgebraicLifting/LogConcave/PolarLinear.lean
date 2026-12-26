import AlgebraicLifting.LogConcave.PolarDifference

/-! The top difference defines a symmetric multilinear form on all
support vectors, vanishing on linear functions of the normals. -/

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


variable (hc : D.C.Nonempty)

def value (v : Fin (n+1) → ρ → ℝ) := delta D (exists_good hc v).choose v

theorem at_base (hh : Good D h v) : value hc v = delta D h v :=
  delta_independent hc (exists_good hc v).choose_spec hh

theorem value_cone (hv : ∀ j, v j ∈ D.C) :
    value hc v = mixedVolume (fun j => D.K (v j)) :=
  delta_cone (exists_good hc v).choose_spec.base hv

theorem value_add (v : Fin (n+1) → ρ → ℝ) (i : Fin (n+1)) (x y : ρ → ℝ) :
    value hc (update v i (x+y)) = value hc (update v i x) + value hc (update v i y) := by
  obtain ⟨h,hh⟩ := exists_good hc (update v i x)
  obtain ⟨k,hk⟩ := exists_good hc (update v i (x+y))
  have hh' := hh.shift hk.base
  have hk' : Good D (h+k) (update v i (x+y)) := by rw [add_comm]; exact hk.shift hh.base
  rw [at_base hc hk',at_base hc hh',at_base hc (good_tail hh' hk'),delta_add]

theorem value_split (v : Fin (n+1) → ρ → ℝ) (i : Fin (n+1)) (y : ρ → ℝ) :
    value hc (update v i (v i+y)) = value hc v + value hc (update v i y) := by
  rw [value_add,update_eq_self]

theorem value_cone_smul (hv : ∀ j, v j ∈ D.C) (i : Fin (n+1)) {r : ℝ} (hr : 0 < r) :
    value hc (update v i (r • v i)) = r * value hc v := by
  have hw (j) : update v i (r • v i) j ∈ D.C := by
    by_cases hj : j = i
    · rw [hj,update_self]
      exact D.scale (hv i) hr
    rw [update_of_ne hj]
    exact hv j
  have he := mixed_smul (fun j => D.body (hv j)) i (D.body (hv i)) hr.le
  rw [value_cone hc hw,value_cone hc hv]
  change mixedVolume (region D.L ∘ update v i (r • v i)) = _
  rw [comp_update,D.scale_eq (hv i) hr]
  rw [update_eq_self] at he
  exact he

theorem value_pos_smul (i : Fin (n+1)) {r : ℝ} (hr : 0 < r) (v : Fin (n+1) → ρ → ℝ) :
    value hc (update v i (r • v i)) = r * value hc v := by
  apply extend hc (fun v => value hc (update v i (r • v i)) = r * value hc v)
  · exact fun _ hv => value_cone_smul hc hv i hr
  intro v j y _ _ h₁ h₂
  rw [value_split,mul_add] at h₁
  by_cases hij : i = j
  · subst j
    simp only [update_self,update_idem,smul_add] at h₁ h₂
    rw [value_add,h₂] at h₁
    exact add_right_cancel h₁
  simp only [update_of_ne hij,update_comm (Ne.symm hij)] at h₁ h₂
  have h := value_split hc (update v i (r • v i)) j y
  rw [update_of_ne (Ne.symm hij)] at h
  rw [h,h₂] at h₁
  exact add_right_cancel h₁

theorem value_zero (v : Fin (n+1) → ρ → ℝ) (i : Fin (n+1)) :
    value hc (update v i 0) = 0 := by
  have h := value_add hc v i 0 0
  rw [zero_add] at h
  exact (add_eq_left.mp h.symm)

theorem value_neg (v : Fin (n+1) → ρ → ℝ) (i : Fin (n+1)) (x : ρ → ℝ) :
    value hc (update v i (-x)) = -value hc (update v i x) := by
  have h := value_add hc v i (-x) x
  rw [neg_add_cancel,value_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem value_smul (v : Fin (n+1) → ρ → ℝ) (i : Fin (n+1)) (r : ℝ) (x : ρ → ℝ) :
    value hc (update v i (r • x)) = r * value hc (update v i x) := by
  rcases lt_trichotomy 0 r with hr|rfl|hr
  · simpa only [update_self,update_idem] using value_pos_smul hc i hr (update v i x)
  · rw [zero_smul,value_zero,zero_mul]
  have he := value_pos_smul hc i (neg_pos.mpr hr) (update v i x)
  rw [update_self,update_idem,neg_smul,value_neg,neg_mul,neg_inj] at he
  exact he

def form : SupportForm n ρ := MultilinearMap.mk' (value hc) (value_add hc) (value_smul hc)

theorem value_perm (v : Fin (n+1) → ρ → ℝ) (σ : Equiv.Perm (Fin (n+1))) :
    value hc (fun j => v (σ j)) = value hc v := by
  obtain ⟨h,hh⟩ := exists_good hc v
  have hk : Good D h (fun j => v (σ j)) := by
    intro s
    simpa only [corner,sum_image σ.injective.injOn] using hh (s.image σ)
  rw [at_base hc hk,at_base hc hh,delta_perm]

end AlgebraicLifting.LogConcave.Polar
