import AlgebraicLifting.LogConcave.FanSpectrum
import AlgebraicLifting.LogConcave.KernelPair

/-! Vanishing at a single interior support vector propagates to the whole chamber. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Matrix

variable {ρ : Type} [Fintype ρ] {D : Chamber 2 ρ}
variable {r x y u w : ρ → ℝ} {A : Matrix ρ ρ ℝ}

theorem radical (ha : SupportMatrix D r A) (hr : r ∈ D.C) (hu : u ∈ D.C)
    (hw : bilinear A u w = 0) (hz : bilinear A w w = 0) (z : ρ → ℝ) :
    bilinear A z w = 0 := by
  refine ChamberPolar.linear_bound (b := bilinear A z z) (d := bilinear A u z ^ 2)
    (ha.diagonal hr hu) ?_
  intro s
  have h := ha.reverse_cs hr u (ha.diagonal hr hu) (z - s • w)
  rw [bilinear_quad ha.symmetric,bilinear_right,hw,hz,mul_zero,mul_zero,add_zero,sub_zero] at h
  exact h

theorem exchange_last (P Q R : Shape 3) :
    mixedVolume ![P,Q,R] = mixedVolume ![R,Q,P] := by
  rw [← mixed_perm ![P,Q,R] (Equiv.swap 0 2)]
  apply congrArg (mixedVolume (ι := Fin 3))
  funext i
  fin_cases i <;> rfl

omit [Fintype ρ] in
theorem fixed_sum (hx : x ∈ D.C) (hy : y ∈ D.C) (hu : u ∈ D.C) (hr : r ∈ D.C)
    {t : ℝ} (ht : 0 < t) :
    mixedVolume ![D.K x,D.K y,D.K (r+t • u)] =
      mixedVolume ![D.K x,D.K y,D.K r] + t * mixedVolume ![D.K x,D.K y,D.K u] := by
  rw [exchange_last,exchange_last _ _ (D.K r),exchange_last _ _ (D.K u)]
  let g : Fin 2 → ρ → ℝ := ![y,x]
  have hg : ∀ j, g j ∈ D.C := by intro j; fin_cases j <;> first | exact hy | exact hx
  have e (a : ρ → ℝ) : mixedVolume ![D.K a,D.K y,D.K x] = Facet.value D g a := by
    unfold Facet.value
    apply congrArg (mixedVolume (ι := Fin 3))
    funext j
    fin_cases j <;> rfl
  rw [e,e,e,Facet.value_add hg hr (D.scale hu ht),Facet.value_scale hg hu ht]

theorem transfer_null (hx : x ∈ D.C) (hy : y ∈ D.C) (hr : r ∈ D.C)
    (ha : SupportMatrix D r A) (hw : ∀ z, bilinear A z (x-y) = 0)
    (hu : u ∈ D.C) {B : Matrix ρ ρ ℝ} (hb : SupportMatrix D u B) :
    bilinear B r (x-y) = 0 := by
  have h := hw u
  simp only [bilinear,mulVec_sub,dotProduct_sub] at h ⊢
  change bilinear B r x - bilinear B r y = 0
  change bilinear A u x - bilinear A u y = 0 at h
  rwa [← hb.represents _ hr _ hx,← hb.represents _ hr _ hy,exchange_last,exchange_last _ (D.K y),
    ha.represents _ hu _ hx,ha.represents _ hu _ hy]

theorem propagate_null (hx : x ∈ D.C) (hy : y ∈ D.C) (hr : r ∈ D.C)
    (ha : SupportMatrix D r A) (hw : ∀ z, bilinear A z (x-y) = 0)
    (hu : u ∈ D.C) {B : Matrix ρ ρ ℝ} (hb : SupportMatrix D u B) (z : ρ → ℝ) :
    bilinear B z (x-y) = 0 := by
  have h := transfer_null hx hy hr ha hw hu hb
  refine radical hb hu hr h (le_antisymm (hb.rebase hu r (hb.diagonal hu hr) _ h) ?_) z
  obtain ⟨t,ht,hv⟩ := shrink hr u
  obtain ⟨C,hc⟩ := support_matrix hv
  have hc' := hc.rebase hv r (hc.diagonal hv hr) _ (transfer_null hx hy hr ha hw hv hc)
  have he (a) (ha' : a ∈ D.C) (b) (hb' : b ∈ D.C) :
      bilinear A a b = bilinear C a b + t * bilinear B a b := by
    have e := fixed_sum ha' hb' hu hv ht
    rw [sub_add_cancel,ha.represents _ ha' _ hb',hc.represents _ ha' _ hb',
      hb.represents _ ha' _ hb'] at e
    exact e
  have eq : bilinear A (x-y) (x-y) =
      bilinear C (x-y) (x-y) + t * bilinear B (x-y) (x-y) := by
    rw [show x-y = x - (1:ℝ) • y by rw [one_smul],bilinear_quad ha.symmetric,
      bilinear_quad hc.symmetric,bilinear_quad hb.symmetric,he _ hx _ hx,he _ hx _ hy,he _ hy _ hy]
    ring
  rw [hw] at eq
  exact nonneg_of_mul_nonneg_right (by linarith only [eq,hc']) ht

end AlgebraicLifting.Uniqueness
