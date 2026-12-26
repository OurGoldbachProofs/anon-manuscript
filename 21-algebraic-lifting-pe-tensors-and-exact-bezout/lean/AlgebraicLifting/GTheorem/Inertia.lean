import AlgebraicLifting.GTheorem.Flip
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! Inertia of the full (possibly singular) forms. A regular segment only needs constant rank. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

variable {n : ℕ}

abbrev SquareForm (n : ℕ) := QuadraticForm ℝ (E n)

def nullity (Q : SquareForm n) := finrank ℝ Q.radical

theorem inertia_rank (Q : SquareForm n) :
    sigPos Q + sigNeg Q + nullity Q = finrank ℝ (E n) :=
  QuadraticForm.sigPos_add_sigNeg_add_radical

theorem positive_open (P : unitInterval → SquareForm n)
    (hc : Continuous (fun tx : unitInterval × E n => P tx.1 tx.2)) (t : unitInterval) :
    ∀ᶠ r in 𝓝 t, sigPos (P t) ≤ sigPos (P r) := by
  obtain ⟨V,he,hp⟩ := exists_finrank_eq_sigPos_and_posDef (P t)
  have hc' : Continuous (fun tx : unitInterval × V => P tx.1 tx.2.val) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hpos := isOpen_lt (continuous_const (y := (0 : ℝ))) hc'
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    (isCompact_sphere (0 : V) 1) hpos (by
      rintro ⟨r,w⟩ ⟨hr,hw⟩
      have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
      change 0 < P r w.val
      rw [show r = t from Set.mem_singleton_iff.mp hr]
      exact hp w (norm_ne_zero_iff.mp (hw'.trans_ne one_ne_zero)))
  filter_upwards [hu.mem_nhds (h₁ (Set.mem_singleton _))] with r hr
  rw [← he]
  apply le_sigPos_of_posDef
  intro w hw
  have hnorm : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : V) 1 := by
    simp [norm_smul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fun h => hw (Subtype.ext h)))
  have h : 0 < P r (‖w‖⁻¹ • w.val) := h₃ (show (r,‖w‖⁻¹ • w) ∈ u ×ˢ v from ⟨hr,h₂ hnorm⟩)
  rw [QuadraticMap.map_smul,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg _)

theorem inertia_segment (P : unitInterval → SquareForm n)
    (hc : Continuous (fun tx : unitInterval × E n => P tx.1 tx.2))
    (hr : ∀ t, nullity (P t) = nullity (P 0)) : sigNeg (P 0) = sigNeg (P 1) := by
  have h : IsLocallyConstant (fun t => sigNeg (P t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [positive_open P hc t, positive_open (fun t => -P t) hc.neg t] with r hp hn
    change sigNeg (P t) ≤ sigNeg (P r) at hn
    have h₀ := inertia_rank (P t)
    have h₁ := inertia_rank (P r)
    rw [hr] at h₀ h₁
    omega
  exact h.apply_eq_of_preconnectedSpace 0 1

theorem positive_step {Q R : SquareForm n} (l : E n →ₗ[ℝ] ℝ)
    (he : ∀ x, l x = 0 → R x = Q x) : sigPos R ≤ sigPos Q + 1 := by
  obtain ⟨V,hr,hp⟩ := exists_finrank_eq_sigPos_and_posDef R
  have hk : finrank ℝ (V ⊓ LinearMap.ker l : Submodule ℝ _) ≤ sigPos Q := by
    apply le_sigPos_of_posDef
    intro x hx
    rw [restrict_apply,← he _ (LinearMap.mem_ker.mp x.property.2)]
    exact hp ⟨x.val,x.property.1⟩ (fun h => hx (Subtype.ext (congrArg (fun y : V => y.val) h)))
  have hm := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker l)
  have ht := (V ⊔ LinearMap.ker l).finrank_le
  have hg := l.finrank_range_add_finrank_ker
  have hh := (LinearMap.range l).finrank_le
  rw [Module.finrank_self] at hh
  omega

theorem positive_mono {Q R : SquareForm n} (he : ∀ x, Q x ≤ R x) : sigPos Q ≤ sigPos R := by
  obtain ⟨V,hv,hp⟩ := exists_finrank_eq_sigPos_and_posDef Q
  rw [← hv]
  exact le_sigPos_of_posDef R fun x hx => lt_of_lt_of_le (hp x hx) (he x.val)

theorem inertia_jump {Q R : SquareForm n} {c : ℝ} (l : E n →ₗ[ℝ] ℝ)
    (he : ∀ x, R x = Q x + c * (l x)^2) (hr : nullity Q = nullity R + 1) :
    sigNeg R = sigNeg Q + if c < 0 then 1 else 0 := by
  have hh : ∀ x, l x = 0 → R x = Q x := fun x hx => by rw [he,hx]; ring
  have h₁ := positive_step l hh
  have h₂ : sigNeg R ≤ sigNeg Q + 1 :=
    positive_step (Q := -Q) (R := -R) l fun x hx => by rw [neg_apply,neg_apply,hh x hx]
  have hq := inertia_rank Q
  have hr' := inertia_rank R
  split
  · rename_i hc
    have h : sigPos R ≤ sigPos Q := positive_mono fun x => by
      rw [he]; exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _))
    omega
  rename_i hc
  have h : sigNeg R ≤ sigNeg Q := positive_mono (Q := -R) (R := -Q) fun x => by
    rw [neg_apply,neg_apply,he]
    exact neg_le_neg (le_add_of_nonneg_right (mul_nonneg (not_lt.mp hc) (sq_nonneg _)))
  omega

end AlgebraicLifting.GTheorem.McMullen
