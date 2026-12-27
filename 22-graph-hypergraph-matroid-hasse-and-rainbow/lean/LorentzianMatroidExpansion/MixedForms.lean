module
public import LorentzianMatroidExpansion.CubicDescent
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

open Filter Topology
variable {I : Type} [Fintype I] {p : Table I}

def liftDirs (vs : List (Vec I)) (t : ℝ) := vs.map fun v i => v i + t

theorem lift_cont (p : Table I) (vs : List (Vec I)) (s : Multiset I) :
    Continuous (fun t => mix p (liftDirs vs t) s) := by
  induction vs generalizing s with
  | nil => exact continuous_const
  | cons v vs ih =>
    apply continuous_finsetSum
    exact fun i _ => (continuous_const.add continuous_id).mul (ih (i ::ₘ s))

theorem close_positive (p : Table I) (vs : List (Vec I))
    (hp : ∀ t : ℝ, 0 < t → OnePos (hess (mix p (liftDirs vs t)) 0)) :
    OnePos (hess (mix p vs) 0) := by
  let q (x y : Vec I) (t : ℝ) := form (hess (mix p (liftDirs vs t)) 0) x y
  have cont (x y : Vec I) : Continuous (q x y) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    exact fun j _ => ((lift_cont p vs (i ::ₘ j ::ₘ 0)).mul continuous_const).mul continuous_const
  have e : liftDirs vs 0 = vs := by simp [liftDirs]
  intro x y h
  have pos : 0 < q x x 0 := by simpa [q, e] using h
  have lim (u v : Vec I) : Tendsto (q u v) (𝓝[>] 0) (𝓝 (q u v 0)) :=
    (cont u v).continuousWithinAt
  have z := le_of_tendsto_of_tendsto ((lim x x).mul (lim y y)) ((lim x y).pow 2)
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), q x x t * q y y t ≤ q x y t ^ 2 from by
      filter_upwards [self_mem_nhdsWithin, (lim x x).eventually (lt_mem_nhds pos)] with t ht hx
      exact hp t ht x y hx)
  simpa [q,e] using z

variable [DecidableEq I] {d : ℕ}

theorem Lorentzian.interior (vs : List (Vec I))
    (hp : Lorentzian (vs.length + 2) p) (hv : ∀ v ∈ vs, ∀ i, 0 < v i) :
    OnePos (hess (mix p vs) 0) := by
  induction vs generalizing p with
  | nil => exact hp.test 0 (by simp)
  | cons v vs ih =>
    have hw : ∀ u ∈ vs, ∀ i, 0 < u i := fun u hu => hv u (by simp [hu])
    apply cubic_descent _ _ (mixed_connected hp.nn hp.exch hw (hv v (by simp)))
    intro i
    rw [← mix_slot]
    exact ih (hp.atSlot i) hw

theorem Lorentzian.good (hp : Lorentzian d p) : Good d p := by
  intro vs hvs hv
  subst d
  apply close_positive
  intro t ht
  apply Lorentzian.interior
  · simpa [liftDirs] using hp
  intro u hu
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hu
  exact fun i => add_pos_of_nonneg_of_pos (hv v hv' i) ht

theorem Lorentzian.af (hp : Lorentzian d p) (vs : List (Vec I)) (hl : vs.length + 2 = d)
    (hv : ∀ v ∈ vs, ∀ i, 0 ≤ v i) (x y : Vec I) (hy : ∀ i, 0 ≤ y i) :
    let H := hess (mix p vs) 0
    form H x x * form H y y ≤ form H x y ^ 2 :=
  (hp.good vs hl hv).af x y (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp.nn.mix hv _) (hy i)) (hy j))

end LorentzianMatroidExpansion
