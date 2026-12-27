module
public import LorentzianMatroidExpansion.MasonNewton
public import LorentzianMatroidExpansion.Substitutions
public import LorentzianMatroidExpansion.MinorWallRayleigh
public import LorentzianMatroidExpansion.CapGurvits

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

open Capacity
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem orthant_test (A : Kernel I) (hs : Symm A) (ha : ∀ i j, 0 ≤ A i j) :
    OnePos A ↔ ∀ x : Vec I, (∀ i, 0 < x i) → 0 < form A x x →
      ∀ y, form A x x * form A y y ≤ form A x y ^ 2 := by
  refine ⟨fun h x _ hx y => h x y hx, ?_⟩
  intro h
  by_cases hz : ∀ i j, A i j = 0
  · rw [show A = fun _ _ => 0 from funext fun i => funext (hz i)]
    exact one_zero
  push Not at hz
  obtain ⟨i,j,he⟩ := hz
  have hm : 0 < form A 1 1 := by
    simp only [form,Pi.one_apply,mul_one]
    exact sum_pos' (fun i _ => sum_nonneg fun j _ => ha i j)
      ⟨i,mem_univ _,sum_pos' (fun j _ => ha i j) ⟨j,mem_univ _,(ha i j).lt_of_ne he.symm⟩⟩
  apply one_of_cut hs (functional (fun i => ∑ j, A i j))
  intro y hy
  have e : form A 1 y = 0 := by
    rw [hs.flip]
    change ∑ i, (∑ j, A i j) * y i = 0 at hy
    simpa [form,sum_mul] using hy
  have q := h 1 (fun _ => one_pos) hm y
  rw [e,zero_pow (by decide : 2 ≠ 0)] at q
  exact nonpos_of_mul_nonpos_right q hm

/-- The loss in the universal two-coordinate inequality is 2(d-1)/d. -/
theorem correlation_factor {p : Table I} {n : ℕ} (hp : Lorentzian (n+2) p)
    (x : Vec I) (hx : ∀ i, 0 < x i) (i j : I) :
    (n+2 : ℝ) * Capacity.eval p (n+2) x * Capacity.eval (slot (slot p i) j) n x ≤
      2 * (n+1 : ℝ) * Capacity.eval (slot p i) (n+1) x * Capacity.eval (slot p j) (n+1) x := by
  have h : Lorentzian 2 (along p x n) :=
    Lorentzian.along (by rw [Nat.add_comm 2]; exact hp) (fun i => (hx i).le)
  have k := MinorWall.rank_two_rayleigh h x hx i j
  have e (a : I) : form (hess (along p x n) 0) (point a) x =
      Capacity.diag (slot p a) (n+1) x := by
    rw [form_deriv,deriv_comm,deriv_point,Capacity.diag,List.replicate_succ,mix_cons,mix_slot]
    rfl
  rw [e,e,form_deriv] at k
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [Capacity.eval, Capacity.diag,List.replicate_succ, mix_cons,mix_slot,slot,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [along,hess,Capacity.diag,mix_slot,List.replicate_succ,mix_cons] at k
  field_simp
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)+2 by positivity)]

end LorentzianMatroidExpansion
