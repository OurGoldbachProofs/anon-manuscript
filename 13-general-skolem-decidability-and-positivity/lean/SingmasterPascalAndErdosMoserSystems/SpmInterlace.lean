module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem critical_gap {l i : ℕ} (hi : i < l - 1) :
    ∃ x : ℝ, x ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1) ∧
      (descPochhammer ℝ l).derivative.eval x = 0 := by
  have h : (descPochhammer ℝ l).eval (i : ℝ) =
      (descPochhammer ℝ l).eval (i + 1 : ℝ) := by
    rw [← Nat.cast_succ, descPochhammer_eval_natCast_of_lt (by omega),
      descPochhammer_eval_natCast_of_lt (by omega)]
  obtain ⟨z,hz,e⟩ := exists_deriv_eq_zero (by linarith : (i : ℝ) < i+1)
    (descPochhammer ℝ l).continuousOn h
  exact ⟨z,hz,by rwa [← Polynomial.deriv]⟩

theorem complex_critical {l : ℕ} (hl : 2 ≤ l) {z : ℂ}
    (h : (descPochhammer ℂ l).derivative.eval z = 0) :
    ∃ x : ℝ, (x : ℂ) = z ∧ 0 < x ∧ x < l - 1 := by
  classical
  let p := (descPochhammer ℂ l).derivative
  have hd : p.natDegree = l - 1 := by simp [p, Polynomial.natDegree_derivative]
  have hp : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  choose f hf df using fun i : Fin (l-1) => critical_gap i.isLt
  let g : Fin (l-1) → ℂ := fun i => (f i : ℂ)
  have s : StrictMono f := by
    intro i j hij
    have a : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (hf i).2.trans_le (a.trans (hf j).1.le)
  have inj : Function.Injective g := fun _ _ e => s.injective (Complex.ofReal_injective e)
  have sub : Finset.univ.image g ⊆ p.roots.toFinset := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    change (descPochhammer ℂ l).derivative.eval (Complex.ofRealHom (f i)) = 0
    rw [← descPochhammer_map Complex.ofRealHom, Polynomial.derivative_map,
      Polynomial.eval_map_apply, df, map_zero]
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, ← hd]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have mem : z ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact h
  rw [← eq] at mem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
  refine ⟨f i,rfl,lt_of_le_of_lt (Nat.cast_nonneg _) (hf i).1, (hf i).2.trans_le ?_⟩
  have a : (i.val : ℝ) + 2 ≤ l := by exact_mod_cast (show i.val + 2 ≤ l by omega)
  linarith

end Spm
