import AlgebraicLifting.LogConcave.KernelPair

/-! The support form for an arbitrary list of fixed bodies and the radical at equality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Function ChamberPolar
namespace Hessian
variable {n : ℕ} {ρ : Type} [DecidableEq ρ] {D : Chamber (n+1) ρ}
  (p : ChamberPolar D) {x y r w : ρ → ℝ} {F : Fin n → ρ → ℝ}

def B (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) := p.T (Fin.cons x (Fin.cons y F))

theorem symmetric (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) : B p F x y = B p F y x :=
  (show SymmetricSlots p.T from p.perm).exchange x y F

theorem shift (F : Fin n → ρ → ℝ) (x y z : ρ → ℝ) (s : ℝ) :
    B p F (x - s • y) z = B p F x z - s * B p F y z := by
  let g : Fin (n+2) → ρ → ℝ := Fin.cons x (Fin.cons z F)
  have e := p.T.map_update_sub g 0 x (s • y)
  rw [p.T.map_update_smul] at e
  simp only [g,Fin.update_cons_zero] at e
  exact e

theorem diagonal (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) (s : ℝ) :
    B p F (x - s • y) (x - s • y) =
      B p F x x - 2 * s * B p F y x + s^2 * B p F y y := by
  rw [shift,symmetric _ _ x,symmetric _ _ y,shift,shift,symmetric _ _ x y]
  ring

theorem agrees (hF : ∀ j, F j ∈ D.C) (hx : x ∈ D.C) (hy : y ∈ D.C) :
    B p F x y = slots (fun j => D.K (F j)) (D.K x) (D.K y) := by
  rw [B,p.agrees _ (cons_in hx (cons_in hy hF)),cons_map,cons_map,slots]

variable [Fintype ρ]

theorem positive (hF : ∀ j, F j ∈ D.C) (hx : x ∈ D.C) (hy : y ∈ D.C) :
    0 < B p F x y := by
  rw [B,p.agrees _ (cons_in hx (cons_in hy hF))]
  exact D.family.positive ⟨x,hx⟩ _ (cons_in hx (cons_in hy hF))

omit [Fintype ρ] in
theorem inequality (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C) (z : ρ → ℝ) :
    B p F r r * B p F z z ≤ B p F z r ^ 2 := by
  obtain ⟨s,hs,hsz⟩ := Fan.shrink hr z
  have ha : B p F r r * B p F (r - s • z) (r - s • z) ≤ B p F r (r - s • z) ^ 2 := by
    rw [agrees p hF hr hr,agrees p hF hsz hsz,agrees p hF hr hsz]
    exact mixed_alexandrov_fenchel (fun j => D.body (hF j)) (D.body hr) (D.body hsz)
  rw [diagonal,symmetric _ _ r (r - s • z),shift] at ha
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [ha]

theorem nonpos (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C)
    (hw : B p F w r = 0) : B p F w w ≤ 0 := by
  have ha := inequality p hF hr w
  rw [hw,zero_pow (by decide : 2 ≠ 0)] at ha
  exact nonpos_of_mul_nonpos_right ha (positive p hF hr hr)

theorem radical (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C)
    (hw : B p F w r = 0) (hq : B p F w w = 0) (z : ρ → ℝ) : B p F w z = 0 := by
  refine linear_bound (b := B p F z z) (d := B p F z r ^ 2) (positive p hF hr hr) ?_
  intro s
  have ha := inequality p hF hr (z - s • w)
  rw [diagonal,shift,hw,hq,mul_zero,mul_zero,add_zero,sub_zero] at ha
  exact ha

theorem equality_kernel (hF : ∀ j, F j ∈ D.C) (hx : x ∈ D.C) (hy : y ∈ D.C)
    (he : B p F x y ^ 2 = B p F x x * B p F y y) :
    ∃ t : ℝ, 0 < t ∧ ∀ z, B p F (x - t • y) z = 0 := by
  let s := B p F x y / B p F y y
  have hp := positive p hF hy hy
  have h₁ : s * B p F y y = B p F x y := div_mul_cancel₀ _ hp.ne'
  have h₂ : B p F x x = s * B p F x y := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination -he - B p F x y * h₁
  refine ⟨s,div_pos (positive p hF hx hy) hp,radical p hF hy ?_ ?_⟩
  · rw [shift,h₁,sub_self]
  rw [diagonal,symmetric p F y x,h₂]
  linear_combination s * h₁

end Hessian

end AlgebraicLifting.MinkowskiExist
