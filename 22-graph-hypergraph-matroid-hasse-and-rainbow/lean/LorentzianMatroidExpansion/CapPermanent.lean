module
public import LorentzianMatroidExpansion.CapMultiplicity
public import LorentzianMatroidExpansion.Substitutions
public import LorentzianMatroidExpansion.SharpSupport
public import LorentzianMatroidExpansion.MinorWallMason
public import Mathlib.LinearAlgebra.Matrix.Permanent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity

open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- On the top degree layer this table is the single squarefree monomial. -/
def distinctTable (s : Multiset I) : ℝ := if s.Nodup then 1 else 0

theorem distinct_lorentzian (d : ℕ) :
    Lorentzian d (distinctTable : Table I) where
  nn s := by unfold distinctTable; split <;> norm_num
  exch := Sharp.boxExchange (fun _ => 1) (by
    intro s _
    unfold distinctTable
    rw [← Multiset.nodup_iff_count_le_one]
    split <;> simp_all)
  test s _ := by
    by_cases hd : s.Nodup
    · let w : Vec I := fun i => if i ∈ s then 0 else 1
      have he : hess distinctTable s = MinorWall.parallel id w := by
        funext i j
        by_cases hi : i ∈ s
        · simp [hess, MinorWall.parallel, distinctTable, w, hi]
        by_cases hj : j ∈ s
        · simp [hess, MinorWall.parallel, distinctTable, w, hj]
        by_cases h : i = j
        · simp [hess, MinorWall.parallel, distinctTable, h]
        · simp [hess, MinorWall.parallel, distinctTable, w, h, hi, hj, hd]
      rw [he]
      exact MinorWall.parallel_signature _ _
    · have he : hess distinctTable s = (fun _ _ : I => (0 : ℝ)) := by
        funext i j
        simp [hess, distinctTable, hd]
      rw [he]
      exact one_zero

section
variable {J : Type}

/-- Interchanging a free choice and one entry in the assignment table. -/
def swapEntry (i : I) : J × (I → J) ≃ J × (I → J) where
  toFun z := (z.2 i, Function.update z.2 i z.1)
  invFun z := (z.2 i, Function.update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

def summand (A : I → Vec J) (p : Table J) (s : Finset I) (f : I → J) : ℝ :=
  (∏ i ∈ s, A i (f i)) * p (s.val.map f)

variable [Fintype J]

theorem sum_choice (A : I → Vec J) (p : Table J) (s : Finset I) (i : I) (hi : i ∉ s) :
    (∑ j, ∑ f : I → J, A i j * summand A (slot p j) s f) =
      (Fintype.card J : ℝ) * ∑ f : I → J, summand A p (insert i s) f := by
  let F : J → (I → J) → ℝ := fun j f => A i j * summand A (slot p j) s f
  let G : J → (I → J) → ℝ := fun _ f => summand A p (insert i s) f
  have h : ∑ j, ∑ f, F j f = ∑ j, ∑ f, G j f := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (swapEntry i)
    rintro ⟨j, f⟩
    have hu : ∀ k ∈ s, Function.update f i j k = f k := by
      intro k hk
      have hki : k ≠ i := by rintro rfl; exact hi hk
      exact Function.update_of_ne hki j f
    have hp : (∏ k ∈ s, A k (Function.update f i j k)) = ∏ k ∈ s, A k (f k) := by
      apply prod_congr rfl
      intro k hk
      rw [hu k hk]
    have hm : s.val.map (Function.update f i j) = s.val.map f :=
      Multiset.map_congr rfl hu
    simp only [F, G, summand, swapEntry, Equiv.coe_fn_mk, prod_insert hi, insert_val_of_notMem hi,
      Multiset.map_cons, Function.update_self, hp, hm, slot, mul_assoc]
  simpa only [F, G, sum_const, card_univ, nsmul_eq_mul] using h

/-- Expansion of a mixed derivative. Multiplying by the indicated powers
counts all choices on the unused positions without division. -/
theorem assignment_sum (A : I → Vec J) (p : Table J) (s : Finset I) :
    (Fintype.card J : ℝ)^(Fintype.card I) * pull A p s.val =
      (Fintype.card J : ℝ)^s.card * ∑ f : I → J, summand A p s f := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp [pull, mix_nil, summand]
  | @insert i s hi ih =>
    have h₁ : pull A p (insert i s).val =
        ∑ j, A i j * pull A (slot p j) s.val := by
      rw [insert_val_of_notMem hi, pull_cons, deriv]
      apply sum_congr rfl
      intro j _
      rw [pull, mix_slot]
      rfl
    rw [h₁, card_insert_of_notMem hi, pow_succ, mul_assoc _ (Fintype.card J : ℝ),
      ← sum_choice A p s i hi, mul_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, ih, ← mul_sum, mul_left_comm]

end

theorem assignment_top (A : I → Vec I) (p : Table I) :
    pull A p univ.val = ∑ f : I → I, summand A p univ f := by
  apply mul_left_cancel₀ (scale_pos (Fintype.card I)).ne'
  rw [assignment_sum, card_univ]

theorem matching_sum (A : I → Vec I) :
    pull A distinctTable univ.val = ∑ σ : Equiv.Perm I, ∏ i, A i (σ i) := by
  rw [assignment_top]
  symm
  apply Fintype.sum_of_injective (fun σ : Equiv.Perm I => (σ : I → I))
    (fun a b h => Equiv.ext (congrFun h))
  · intro f hf
    have hn : ¬ (univ.val.map f).Nodup := by
      intro hd
      have hi : Function.Injective f := by
        intro i j hij
        exact (Multiset.nodup_map_iff_inj_on univ.nodup).mp hd i (mem_univ i) j (mem_univ j) hij
      exact hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), rfl⟩
    simp [summand, distinctTable, hn]
  · intro σ
    have hd : (univ.val.map σ).Nodup := (Multiset.nodup_map_iff_inj_on univ.nodup).mpr
      (fun _ _ _ _ e => σ.injective e)
    simp only [summand, distinctTable, ite_eq_left hd, mul_one]

theorem permanent_pull (M : Matrix I I ℝ) :
    pull (fun j i => M i j) distinctTable univ.val = M.permanent := matching_sum _

theorem distinct_value (x : Vec I) :
    eval distinctTable (Fintype.card I) x = ∏ i, x i := by
  have h := matching_sum (fun _ : I => x)
  have g : ∀ σ : Equiv.Perm I, (∏ i, x (σ i)) = ∏ i, x i := fun σ => Equiv.prod_comp σ x
  simp only [pull, List.map_const', Multiset.length_toList, g, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_perm] at h
  rw [show (univ : Finset I).val.card = Fintype.card I from card_univ] at h
  rw [eval, diag, h, mul_div_cancel_left₀ _ (by positivity)]

theorem pull_value (A : I → Vec I) (x : Vec I) :
    eval (pull A distinctTable) (Fintype.card I) x = ∏ i, imageVec A x i := by
  rw [← distinct_value]
  simp [eval, diag, mix_pull, pull, mix_nil]

end LorentzianMatroidExpansion.Capacity
