import AlgebraicLifting.MinkowskiExist.Hessian
import AlgebraicLifting.Convex.Zonotope
import AlgebraicLifting.LogConcave.PolarRigidity
import AlgebraicLifting.Uniqueness.Tangency

/-! Passing a null vector through any finite list of fixed supports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Function ChamberPolar
namespace Hessian
variable {n : ℕ} {ρ : Type} [DecidableEq ρ] {D : Chamber (n+2) ρ}
  (p : ChamberPolar D) {r w : ρ → ℝ} {F : Fin n → ρ → ℝ}

theorem exchange (x y z : ρ → ℝ) (F : Fin n → ρ → ℝ) :
    B p (Fin.cons z F) x y = B p (Fin.cons y F) x z :=
  ((show SymmetricSlots p.T from p.perm).cons x).exchange y z F

theorem vary (x y z a : ρ → ℝ) (s : ℝ) (F : Fin n → ρ → ℝ) :
    B p (Fin.cons (z - s • a) F) x y =
    B p (Fin.cons z F) x y - s * B p (Fin.cons a F) x y := by
  rw [exchange _ _ y,symmetric,shift,symmetric _ _ z,symmetric _ _ a,
    exchange _ _ z,exchange _ _ a]

theorem change_front [Fintype ρ] (hr : r ∈ D.C) (hF : ∀ j, F j ∈ D.C)
    (hw : ∀ z, B p (Fin.cons r F) w z = 0)
    (Y : ρ → ℝ) (hY : Y ∈ D.C) (z : ρ → ℝ) :
    B p (Fin.cons Y F) w z = 0 := by
  have h (X : ρ → ℝ) : B p (Fin.cons X F) w r = 0 := by
    rw [exchange]
    exact hw X
  have hq (X : ρ → ℝ) (hX : X ∈ D.C) : B p (Fin.cons X F) w w ≤ 0 :=
    nonpos p (cons_in hX hF) hr (h X)
  refine radical p (cons_in hY hF) hr (h Y) (le_antisymm (hq Y hY) ?_) z
  obtain ⟨s,hs,hsY⟩ := Fan.shrink hr Y
  have he := hq _ hsY
  rw [vary,hw] at he
  exact nonneg_of_mul_nonneg_right (sub_nonpos.mp he) hs

end Hessian

namespace Hessian
variable {n : ℕ} {ρ : Type} [DecidableEq ρ] {D : Chamber (n+1) ρ} (p : ChamberPolar D)
  {w x y : ρ → ℝ} {F : Fin n → ρ → ℝ}

theorem permute (F : Fin n → ρ → ℝ) (x y : ρ → ℝ) (σ : Equiv.Perm (Fin n)) :
    B p (fun k => F (σ k)) x y = B p F x y :=
  (((show SymmetricSlots p.T from p.perm).cons x).cons y) F σ

variable [Fintype ρ]

theorem replace_slot (hF : ∀ j, F j ∈ D.C) (j : Fin n)
    (hw : ∀ z, B p F w z = 0) (Y : ρ → ℝ) (hY : Y ∈ D.C) :
    ∀ z, B p (update F j Y) w z = 0 := by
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
    have h₂ : (fun k => update F j Y (σ k)) = Fin.cons Y H := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · rw [hσ,update_self,Fin.cons_zero]
      have hne : σ l.succ ≠ j := fun hl => Fin.succ_ne_zero l (σ.injective (hl.trans hσ.symm))
      rw [update_of_ne hne,Fin.cons_succ]
    intro z
    rw [← permute p _ w z σ,h₂]
    refine change_front p (hF j) (fun k => hF (σ k.succ)) ?_ _ hY _
    intro v
    rw [← h₁,permute]
    exact hw v

theorem propagate (hF : ∀ j, F j ∈ D.C) (hw : ∀ z, B p F w z = 0)
    (G : Fin n → ρ → ℝ) (hG : ∀ j, G j ∈ D.C) :
    ∀ z, B p G w z = 0 := by
  have h (s : Finset (Fin n)) (H : Fin n → ρ → ℝ) (hH : ∀ j, H j ∈ D.C)
      (h : ∀ j ∉ s, H j = F j) : ∀ z, B p H w z = 0 := by
    induction s using Finset.induction_on generalizing H with
    | empty =>
      rw [show H = F from funext fun j => h j (notMem_empty _)]
      exact hw
    | insert j s _ ih =>
      have h' (k) : update H j (F j) k ∈ D.C := by
        by_cases hk : k = j
        · rw [hk,update_self]
          exact hF _
        rw [update_of_ne hk]
        exact hH k
      have e := ih _ h' (by
        intro k hks
        by_cases hk : k = j
        · rw [hk,update_self]
        rw [update_of_ne hk]
        exact h k (by simp [hk,hks]))
      simpa only [update_idem,update_eq_self] using replace_slot p h' j e (H j) (hH j)
  exact h univ G hG (by simp)

theorem kernel_translation (hF : ∀ j, F j ∈ D.C) (hx : x ∈ D.C) (hy : y ∈ D.C)
    (hw : ∀ z, B p F (x-y) z = 0) : ∃ v, D.K x = D.K y + {v} := by
  have e (U : Fin (n+1) → ρ → ℝ) (hU : ∀ j, U j ∈ D.C) :
      mixedVolume (Fin.cons (D.K x) (fun j => D.K (U j))) =
      mixedVolume (Fin.cons (D.K y) (fun j => D.K (U j))) := by
    have he := propagate p hF hw (Fin.tail U) (fun j => hU j.succ) (U 0)
    rw [show x-y = x - (1:ℝ) • y by rw [one_smul],shift,one_mul,sub_eq_zero,B,B,
      Fin.cons_self_tail,p.agrees _ (cons_in hx hU),p.agrees _ (cons_in hy hU),
      cons_map,cons_map] at he
    exact he
  refine Uniqueness.equal_volume_translation (D.body hy) (D.body hx) (D.family.pos _ hy)
    (D.family.pos _ hx) (facet_volume_eq D.family hy hx e) ?_
  have eq := e (fun _ => y) (fun _ => hy)
  rw [← Uniqueness.term_self (D.body hy),term,term,coeff_cons,coeff_cons,eq]

end Hessian

end AlgebraicLifting.MinkowskiExist
