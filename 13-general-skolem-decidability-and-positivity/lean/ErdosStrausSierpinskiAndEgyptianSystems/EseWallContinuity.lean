module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {k : ℕ}

/-- The sum of products with each factor omitted in turn. -/
def omitted {A : Type*} [CommSemiring A] (f : Fin k → A) : A :=
  ∑ i, ∏ j ∈ Finset.univ.erase i, f j

theorem lower {m n : ℝ} {f : Fin k → ℝ} (hn : 0 ≤ n) (hf : ∀ i, 0 < f i)
    (h : m * (∏ i, f i) = n * omitted f) (i : Fin k) : n ≤ m * f i := by
  have hprod (j : Fin k) : 0 < ∏ a ∈ Finset.univ.erase j, f a :=
    Finset.prod_pos (fun a _ => hf a)
  have hs : (∏ a ∈ Finset.univ.erase i, f a) ≤ omitted f :=
    Finset.single_le_sum (f := fun j => ∏ a ∈ Finset.univ.erase j, f a)
      (fun j _ => (hprod j).le) (Finset.mem_univ i)
  apply le_of_mul_le_mul_right _ (hprod i)
  rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ i), h]
  exact mul_le_mul_of_nonneg_left hs hn

theorem upper {m n : ℝ} {f : Fin k → ℝ} (hn : 0 ≤ n) (hf : ∀ i, 1 ≤ f i)
    (h : m * (∏ i, f i) = n * omitted f) : m ≤ n * k := by
  have hf' (i : Fin k) := lt_of_lt_of_le zero_lt_one (hf i)
  have hs : omitted f ≤ (k : ℝ) * ∏ i, f i := by
    calc
      _ ≤ ∑ _i : Fin k, ∏ i, f i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.mul_prod_erase _ f hi]
        exact le_mul_of_one_le_left (Finset.prod_pos (fun a _ => hf' a)).le (hf i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ (Finset.prod_pos (s := Finset.univ) (fun a _ => hf' a))
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hn

/-- A finite family of continuous denominators cannot cross zero while the
target denominator stays bounded below by a positive constant. -/
theorem propagate {m b x y : ℝ} {P : Fin k → ℝ → ℝ} (hm : 0 < m) (hb : 0 < b)
    (hxy : x ≤ y) (hc : ∀ i, Continuous (P i)) (hy : ∀ i, 0 < P i y)
    (h : ∀ t ∈ Set.Icc x y, (∀ i, 0 < P i t) → ∀ i, b ≤ m * P i t) :
    ∀ i, 0 < P i x := by
  intro i
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ _⟩
  let F (t : ℝ) := Finset.univ.inf' hne (fun j => m * P j t)
  have hF : Continuous F := Continuous.finset_inf'_apply
    (f := fun j t => m * P j t) hne (fun j _ => continuous_const.mul (hc j))
  have hgap (t : ℝ) (ht : t ∈ Set.Icc x y) (hpos : ∀ j, 0 < P j t) : b ≤ F t :=
    Finset.le_inf' hne _ (fun j _ => h t ht hpos j)
  have hright := hgap y ⟨hxy, le_rfl⟩ hy
  by_contra hleft
  have hl : F x ≤ 0 := le_trans (Finset.inf'_le _ (Finset.mem_univ i))
    (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt hleft))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hxy hF.continuousOn
    (show b / 2 ∈ Set.Icc (F x) (F y) from ⟨by linarith, by linarith⟩)
  have hpos (j : Fin k) : 0 < P j t := by
    have hle : F t ≤ m * P j t := Finset.inf'_le _ (Finset.mem_univ j)
    exact pos_of_mul_pos_right (by linarith : 0 < m * P j t) hm.le
  have hcontra := hgap t ht hpos
  linarith

end Ese.Wall
