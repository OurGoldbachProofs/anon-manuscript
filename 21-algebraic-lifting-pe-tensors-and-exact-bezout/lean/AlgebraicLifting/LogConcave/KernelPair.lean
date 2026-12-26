import AlgebraicLifting.LogConcave.PolarFacet

/-! Restriction of the symmetric polar form to a pair of slots on one facet. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.ChamberPolar
open Function Finset
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

def SymmetricSlots (f : (Fin n → ρ → ℝ) → ℝ) : Prop :=
  ∀ (v : Fin n → ρ → ℝ) (σ : Equiv.Perm (Fin n)), f (fun k => v (σ k)) = f v

theorem SymmetricSlots.cons {f : (Fin (n+1) → ρ → ℝ) → ℝ}
    (h : SymmetricSlots f) (x : ρ → ℝ) :
    SymmetricSlots (n := n) (fun v => f (Fin.cons x v)) := by
  intro v σ
  refine Eq.trans ?_ (h (Fin.cons x v) (Equiv.Perm.decomposeFin.symm (0,σ)))
  apply congrArg f
  funext j
  cases j using Fin.cases with
  | zero => rw [Equiv.Perm.decomposeFin_symm_apply_zero,Fin.cons_zero,Fin.cons_zero]
  | succ j => rw [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.refl_apply,
      Fin.cons_succ,Fin.cons_succ]

theorem SymmetricSlots.exchange {f : (Fin (n+2) → ρ → ℝ) → ℝ}
    (h : SymmetricSlots f) (x y : ρ → ℝ) (F : Fin n → ρ → ℝ) :
    f (Fin.cons x (Fin.cons y F)) = f (Fin.cons y (Fin.cons x F)) := by
  refine Eq.trans ?_ (h (Fin.cons y (Fin.cons x F)) (Equiv.swap 0 (Fin.succ 0)))
  apply congrArg f
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Equiv.swap_apply_left,Fin.cons_succ,Fin.cons_zero,Fin.cons_zero]
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [Equiv.swap_apply_right,Fin.cons_succ,Fin.cons_zero,Fin.cons_zero]
  simp only [Equiv.swap_apply_def,Fin.succ_inj,Fin.succ_ne_zero,↓reduceIte,Fin.cons_succ]

variable [DecidableEq ρ] {D : Chamber (n+2) ρ} (p : ChamberPolar D) (i : ρ)

def facetPair (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) : ℝ :=
  p.T (Fin.cons (Pi.single i 1) (Fin.cons x (Fin.cons y F)))

theorem facetPair_symm (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) :
    p.facetPair i F x y = p.facetPair i F y x :=
  ((show SymmetricSlots p.T from p.perm).cons (Pi.single i 1)).exchange x y F

theorem facetPair_sub (F : Fin n → ρ → ℝ) (x y z : ρ → ℝ) (s : ℝ) :
    p.facetPair i F (x - s • y) z = p.facetPair i F x z - s * p.facetPair i F y z := by
  let g : Fin (n+3) → ρ → ℝ := Fin.cons (Pi.single i 1) (Fin.cons x (Fin.cons z F))
  have e := p.T.map_update_sub g (Fin.succ 0) x (s • y)
  rw [p.T.map_update_smul] at e
  simp only [g,← Fin.cons_update,Fin.update_cons_zero] at e
  exact e

theorem facetPair_diag (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) (s : ℝ) :
    p.facetPair i F (x - s • y) (x - s • y) =
      p.facetPair i F x x - 2 * s * p.facetPair i F y x + s^2 * p.facetPair i F y y := by
  rw [facetPair_sub,facetPair_symm _ _ _ x,facetPair_symm _ _ _ y,facetPair_sub,facetPair_sub,
    facetPair_symm _ _ _ x y]
  ring

variable [Fintype ρ] {F : Fin n → ρ → ℝ} {r w : ρ → ℝ}

/-- No assumption on the second argument is needed after tilting into the chamber. -/
theorem facetPair_af (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C) (z : ρ → ℝ) :
    0 < p.facetPair i F r r ∧
    p.facetPair i F r r * p.facetPair i F z z ≤ p.facetPair i F z r ^ 2 := by
  obtain ⟨s,hs,hsz⟩ := Fan.shrink hr z
  obtain ⟨hp,ha⟩ := p.facet_af i hr hsz hF
  refine ⟨hp,?_⟩
  change p.facetPair i F r r * p.facetPair i F (r - s • z) (r - s • z) ≤
    p.facetPair i F r (r - s • z) ^ 2 at ha
  rw [facetPair_diag,facetPair_symm _ _ _ r (r - s • z),facetPair_sub] at ha
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [ha]

theorem facetPair_nonpos (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C)
    (hw : p.facetPair i F w r = 0) : p.facetPair i F w w ≤ 0 := by
  obtain ⟨hp,ha⟩ := p.facetPair_af i hF hr w
  rw [hw,zero_pow (by decide : 2 ≠ 0)] at ha
  exact nonpos_of_mul_nonpos_right ha hp

/-- An affine function bounded above on the entire line is constant. -/
theorem linear_bound {a b c d : ℝ} (ha : 0 < a)
    (h : ∀ s : ℝ, a * (b - 2 * s * c) ≤ d) : c = 0 := by
  by_contra hc
  let s := (a*b - d - 1) / (2*a*c)
  have e : s * (2*a*c) = a*b - d - 1 :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hc)
  linarith only [h s,e]

/-- An isotropic direction orthogonal to the reference lies in the radical. -/
theorem facetPair_radical (hF : ∀ j, F j ∈ D.C) (hr : r ∈ D.C)
    (hw : p.facetPair i F w r = 0) (hq : p.facetPair i F w w = 0) (z : ρ → ℝ) :
    p.facetPair i F w z = 0 := by
  refine linear_bound (b := p.facetPair i F z z) (d := p.facetPair i F z r ^ 2)
    (p.facetPair_af i hF hr z).1 ?_
  intro s
  have ha := (p.facetPair_af i hF hr (z - s • w)).2
  rw [facetPair_diag,facetPair_sub,hw,hq,mul_zero,mul_zero,add_zero,sub_zero] at ha
  exact ha

end AlgebraicLifting.LogConcave.ChamberPolar
