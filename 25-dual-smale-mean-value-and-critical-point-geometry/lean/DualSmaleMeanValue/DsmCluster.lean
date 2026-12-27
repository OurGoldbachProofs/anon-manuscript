module
public import DualSmaleMeanValue.DsmSpread

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma list_prod (s : Multiset ℂ) (f : ℂ → ℂ[X]) :
    (∏ i, f (s.toList.get i)) = (s.map f).prod := by
  have he := congrArg (fun t : Multiset ℂ => (t.map f).prod) (Multiset.coe_toList s)
  change ((s.toList : Multiset ℂ).map f).prod = _ at he
  rw [Multiset.map_coe,Multiset.prod_coe] at he
  rw [← he, ← List.prod_ofFn, show (fun i => f (s.toList.get i)) = f ∘ s.toList.get from rfl,
    ← List.map_ofFn, List.ofFn_get]

lemma list_sum (s : Multiset ℂ) (f : ℂ → ℝ) :
    (∑ i, f (s.toList.get i)) = (s.map f).sum := by
  have he := congrArg (fun t : Multiset ℂ => (t.map f).sum) (Multiset.coe_toList s)
  change ((s.toList : Multiset ℂ).map f).sum = _ at he
  rw [Multiset.map_coe,Multiset.sum_coe] at he
  rw [← he, ← List.sum_ofFn, show (fun i => f (s.toList.get i)) = f ∘ s.toList.get from rfl,
    ← List.map_ofFn, List.ofFn_get]

def distanceSum (P : ℂ[X]) (z : ℂ) : ℝ :=
  (P.derivative.roots.map (fun a => ‖1-z/a‖)).sum

theorem cluster {P : ℂ[X]} {d : ℕ} {z : ℂ} {b : ℝ}
    (h : Normal P d) (hd : 4 ≤ d) (hz : Crit P z)
    (hmin : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖) (hb : 0 < b) (hb1 : b ≤ 1)
    (hgap : 2 < ((d:ℝ)-2)*b^2)
    (hdis : distanceSum P z ≤ ((d:ℝ)-3)*(1-b) ∨
      ∀ a : ℂ, Crit P a → ‖1-z/a‖ ≤ 1-b) : Sharp P d := by
  classical
  let r := P.derivative.roots
  let s := Finset.univ (α:=Fin r.toList.length)
  let w (i : Fin r.toList.length) := z / r.toList.get i
  have zn := h.crit_ne hz
  have hcard : s.card = d-1 := by simp [s,r,h.crit_card]
  have hc : (s.card:ℝ) = (d:ℝ)-1 := by rw [hcard,Nat.cast_sub (by omega),Nat.cast_one]
  have hci (i : Fin r.toList.length) : Crit P (r.toList.get i) :=
    (mem_roots h.der_ne).mp (Multiset.mem_toList.mp (List.get_mem _ i))
  have hw (i : Fin r.toList.length) (_ : i ∈ s) : ‖w i‖ ≤ 1 := by
    rw [show w i = z / r.toList.get i from rfl,norm_div]
    exact (div_le_one (norm_pos_iff.mpr (h.crit_ne (hci i)))).mpr (hmin _ (hci i))
  have hp : pack s w = P.derivative.comp (C z * X) := by
    rw [h.scaled,factors,Multiset.map_map]
    exact list_prod r (fun a => 1-C (z/a)*X)
  have hzero : (pack s w).eval 1 = 0 := by
    rw [hp,eval_comp,eval_mul,eval_C,eval_X,mul_one]; exact hz
  have hq : area (pack s w) = P.eval z/z := by
    have e := area_der (P.comp (C z * X))
    rw [derivative_comp,derivative_C_mul,derivative_X,mul_one,area_scale,
      ← hp,eval_comp,eval_comp,eval_mul,eval_mul,eval_C,eval_C,eval_X,eval_X,
      mul_one,mul_zero,h.zero,sub_zero] at e
    exact (eq_div_iff zn).mpr ((mul_comm _ _).trans e)
  by_cases he : 1/(d:ℝ) < ‖P.eval z/z‖
  · exact Or.inl ⟨z,zn,hz,he⟩
  have hsmall : ‖((s.card:ℂ)+1)*area (pack s w)‖ ≤ 1 := by
    rw [hq,norm_mul,show ‖(s.card:ℂ)+1‖ = (s.card:ℝ)+1 by norm_cast, hc,sub_add_cancel,mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast (show 0 < d by omega))).mp (not_lt.mp he)
  have hall : ∀ i ∈ s, ∀ j ∈ s, w i = w j := by
    apply concentration s w hb hb1 (by omega) (by rw [hc]; linarith) hw hzero _ hsmall
    intro i hi j hj hij
    rcases hdis with hsum | hball
    · have hsa : ∑ k ∈ s, ‖1-w k‖ = distanceSum P z := list_sum r (fun a => ‖1-z/a‖)
      apply (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        (fun _ _ _ => norm_nonneg _)).trans
      rw [hsa,hc]
      linarith
    · have e := Finset.sum_le_sum (s:=(s.erase i).erase j)
        (fun k _ => hball _ (hci k))
      rw [Finset.sum_const, nsmul_eq_mul,Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩), Finset.card_erase_of_mem hi,
        Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at e
      rw [show (s.card:ℝ)-1-1 = (s.card:ℝ)-2 by ring] at e
      exact e
  refine Or.inr ⟨_, inv_ne_zero zn, h.coincident (by omega) hz ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr (show a ∈ r from ha))
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr
    (show z ∈ r from (mem_roots h.der_ne).mpr hz))
  have e := hall i (Finset.mem_univ _) j (Finset.mem_univ _)
  dsimp only [w] at e
  rw [hi,hj,div_self zn] at e
  exact ((div_eq_one_iff_eq (h.crit_ne ((mem_roots h.der_ne).mp ha))).mp e).symm

theorem degree_eleven_region {P : ℂ[X]} (h : Normal P 11) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hs : distanceSum P z ≤ 528/125 ∨ ∀ a : ℂ, Crit P a → ‖1-z/a‖ ≤ 66/125) :
    Sharp P 11 := by
  apply cluster h (by decide) hz hm (b:=59/125) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hs ⊢
  exact hs

#print axioms list_prod
#print axioms list_sum
#print axioms cluster
#print axioms degree_eleven_region

end DualSmaleMeanValue
