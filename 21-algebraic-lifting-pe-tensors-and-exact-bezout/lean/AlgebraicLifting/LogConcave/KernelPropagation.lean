import AlgebraicLifting.LogConcave.KernelPair

/-! Changing the fixed support numbers one slot at a time preserves a Hessian kernel. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.ChamberPolar
open Function Finset
open scoped Pointwise

variable {n : ℕ} {ρ : Type} [DecidableEq ρ]

section OneSlot

variable {D : Chamber (n+3) ρ} (p : ChamberPolar D) (i : ρ)
variable {r w : ρ → ℝ} {H : Fin n → ρ → ℝ}

theorem facetPair_exchange (x y z : ρ → ℝ) (F : Fin n → ρ → ℝ) :
    p.facetPair i (Fin.cons z F) x y = p.facetPair i (Fin.cons y F) x z :=
  (((show SymmetricSlots p.T from p.perm).cons (Pi.single i 1)).cons x).exchange y z F

theorem facetPair_shift (x y z a : ρ → ℝ) (s : ℝ) (F : Fin n → ρ → ℝ) :
    p.facetPair i (Fin.cons (z - s • a) F) x y =
    p.facetPair i (Fin.cons z F) x y - s * p.facetPair i (Fin.cons a F) x y := by
  rw [facetPair_exchange _ _ _ y,facetPair_symm,facetPair_sub,
    facetPair_symm _ _ _ z,facetPair_symm _ _ _ a,
    facetPair_exchange _ _ _ z,facetPair_exchange _ _ _ a]

variable [Fintype ρ]

/-- The square is nonpositive for every choice of the changed argument. Applying
this also at a short step backwards from its zero forces the square to vanish. -/
theorem facetPair_replace (hr : r ∈ D.C) (hH : ∀ j, H j ∈ D.C)
    (hw : ∀ z, p.facetPair i (Fin.cons r H) w z = 0)
    (Y : ρ → ℝ) (hY : Y ∈ D.C) (z : ρ → ℝ) :
    p.facetPair i (Fin.cons Y H) w z = 0 := by
  have h (X : ρ → ℝ) : p.facetPair i (Fin.cons X H) w r = 0 := by
    rw [facetPair_exchange]
    exact hw X
  have hq (X : ρ → ℝ) (hX : X ∈ D.C) : p.facetPair i (Fin.cons X H) w w ≤ 0 :=
    p.facetPair_nonpos i (cons_in hX hH) hr (h X)
  refine p.facetPair_radical i (cons_in hY hH) hr (h Y) (le_antisymm (hq Y hY) ?_) z
  obtain ⟨s,hs,hsY⟩ := Fan.shrink hr Y
  have he := hq _ hsY
  rw [facetPair_shift,hw] at he
  exact nonneg_of_mul_nonneg_right (sub_nonpos.mp he) hs

end OneSlot

variable {D : Chamber (n+2) ρ} (p : ChamberPolar D) (i : ρ)

theorem facetPair_perm (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) (σ : Equiv.Perm (Fin n)) :
    p.facetPair i (fun k => F (σ k)) x y = p.facetPair i F x y :=
  ((((show SymmetricSlots p.T from p.perm).cons (Pi.single i 1)).cons x).cons y) F σ

variable [Fintype ρ] {r w : ρ → ℝ}

theorem facetPair_restore (hr : r ∈ D.C) (F : Fin n → ρ → ℝ) (hF : ∀ j, F j ∈ D.C)
    (j : Fin n) (hw : ∀ z, p.facetPair i (update F j r) w z = 0) :
    ∀ z, p.facetPair i F w z = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let σ := Equiv.swap 0 j
    let H := fun k : Fin n => F (σ k.succ)
    have hσ : σ 0 = j := Equiv.swap_apply_left _ _
    have h₁ : (fun k => F (σ k)) = Fin.cons (F j) H := by
      funext k
      refine Fin.cases ?_ (fun _ => rfl) k
      rw [hσ,Fin.cons_zero]
    have h₂ : (fun k => update F j r (σ k)) = Fin.cons r H := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · rw [hσ,update_self,Fin.cons_zero]
      have hne : σ l.succ ≠ j := fun hl => Fin.succ_ne_zero l (σ.injective (hl.trans hσ.symm))
      rw [update_of_ne hne,Fin.cons_succ]
    intro z
    rw [← p.facetPair_perm i F w z σ,h₁]
    refine p.facetPair_replace i hr (fun k => hF (σ k.succ)) ?_ _ (hF j) _
    intro x
    rw [← h₂,facetPair_perm]
    exact hw x

theorem propagate_kernel (hr : r ∈ D.C)
    (hw : ∀ z : ρ → ℝ, p.T (Fin.cons (Pi.single i 1)
      (Fin.cons w (Fin.cons z (fun _ => r)))) = 0) :
    ∀ U : Fin (n+1) → ρ → ℝ, (∀ j, U j ∈ D.C) →
      p.T (Fin.cons (Pi.single i 1) (Fin.cons w U)) = 0 := by
  have h (s : Finset (Fin n)) (F : Fin n → ρ → ℝ) (hF : ∀ j, F j ∈ D.C)
      (h : ∀ j ∉ s, F j = r) : ∀ z, p.facetPair i F w z = 0 := by
    induction s using Finset.induction_on generalizing F with
    | empty =>
      rw [show F = (fun _ => r) from funext fun j => h j (notMem_empty _)]
      exact hw
    | insert j s _ ih =>
      refine p.facetPair_restore i hr F hF j (ih _ ?_ ?_)
      · intro k
        by_cases hk : k = j
        · rw [hk,update_self]
          exact hr
        rw [update_of_ne hk]
        exact hF k
      intro k hks
      by_cases hk : k = j
      · rw [hk,update_self]
      rw [update_of_ne hk]
      exact h k (by simp [hk,hks])
  intro U hU
  have he := h univ (Fin.tail U) (fun j => hU j.succ) (by simp) (U 0)
  rw [facetPair,Fin.cons_self_tail] at he
  exact he

end AlgebraicLifting.LogConcave.ChamberPolar
