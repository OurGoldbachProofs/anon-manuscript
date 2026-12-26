import AlgebraicLifting.MultiResV8.DualGrid
import AlgebraicLifting.MultiResV8.SelectColumns

/-! A split specialization of the universal matrix, valid over every infinite field. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant Matrix Module

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical

variable {K : Type} [Field K]

def splitForms (τ : ι → β) (d : Option ι → β → ℕ) (t : Params ι β K) (i : Option ι) :=
  split τ t i (labels (d i))

def table (τ : ι → β) (d : Option ι → β → ℕ) (t : Params ι β K) :=
  coefficients τ d (splitForms τ d t)

theorem forms_hom (t : Params ι β K) (i : Option ι) :
    BlockHomogeneous (Sum.elim id τ) (d i) (splitForms τ d t i) := by
  intro j
  have h := split_hom (τ := τ) t i (labels (d i)) j
  rw [labels_mult] at h
  exact h

theorem form_table (t : Params ι β K) (i : Option ι) :
    form (table τ d t) i = splitForms τ d t i := form_coefficients (forms_hom t) i

def rowFunctional (x : Rows τ d → K) : Dual K (Poly τ K) :=
  ∑ u, x u • lcoeff K u.val

theorem row_apply (x : Rows τ d → K) (p : Poly τ K) :
    rowFunctional x p = ∑ u, x u * p.coeff u.val := by
  simp [rowFunctional,LinearMap.sum_apply]

theorem row_zero {x : Rows τ d → K} (h : rowFunctional x = 0) : x = 0 := by
  funext u
  have he := DFunLike.congr_fun h (monomial u.val 1)
  rw [row_apply,Fintype.sum_eq_single u] at he
  · simpa using he
  intro v hv
  rw [coeff_monomial,ite_eq_right (fun e => hv (Subtype.ext e.symm)),mul_zero]

theorem row_supported (x : Rows τ d → K) :
    Supported τ (critical τ d) (rowFunctional x) := by
  intro p j n hp hn
  rw [row_apply]
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
  by_contra hc
  exact hn ((hp hc).symm.trans (u.property j))

theorem test_linear (p : Poly τ K) :
    ∃ z : Dual K (Rows τ d → K), ∀ x, z x = rowFunctional x p := by
  refine ⟨∑ u : Rows τ d, p.coeff u.val • (LinearMap.proj u),fun x => ?_⟩
  rw [row_apply,LinearMap.sum_apply]
  exact sum_congr rfl fun u _ => mul_comm _ _

theorem split_annihilator (t : Params ι β K) (x : Rows τ d → K) (i : Option ι)
    (h : ∀ c : Cols τ d, c.1 = i → (x ᵥ* macaulay (table τ d t)) c = 0)
    (p : Poly τ K) : rowFunctional x (p * split τ t i (labels (d i))) = 0 := by
  change rowFunctional x (p * splitForms τ d t i) = 0
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul,map_add,hp,hq,add_zero]
  | monomial e a =>
    by_cases he : ∀ j, Finsupp.weight (blockWeight (Sum.elim id τ) j) e =
        (critical τ d - d i) j
    · let c : Cols τ d := ⟨i,⟨e,he⟩⟩
      have hc : rowFunctional x (monomial e 1 * form (table τ d t) i) = 0 := by
        rw [row_apply]
        exact h c rfl
      rw [form_table] at hc
      have ha : monomial e a = a • (monomial e 1 : Poly τ K) := by
        rw [← map_smul,smul_eq_mul,mul_one]
      rw [ha,smul_mul_assoc,map_smul,hc,smul_zero]
    push Not at he
    obtain ⟨j,hj⟩ := he
    apply row_supported x _ j _ ((isWeightedHomogeneous_monomial _ _ _ rfl).mul (forms_hom t i j))
    intro hz
    rw [Pi.sub_apply,← hz,Nat.add_sub_cancel] at hj
    exact hj rfl

theorem full_rank (t : Params ι β K) (x : Rows τ d → K)
    (h : x ᵥ* macaulay (table τ d t) = 0) : x = 0 := by
  let S := fun i => labels (d i)
  have hb : Bounds τ (critical τ d) S := by
    intro j
    simp only [occupied,S,labels_mult,critical]
    omega
  have hc : Fintype.card ι < Fintype.card (Option ι) := by simp
  obtain ⟨T,hT,ht⟩ := grid_tests τ t (Function.Embedding.refl _) _ S hc.le hb
  rw [grid_empty _ _ hc,card_empty,nonpos_iff_eq_zero,card_eq_zero] at hT
  apply row_zero
  refine ht _ (row_supported x) (fun i => split_annihilator t x i ?_) (by simp [hT])
  exact fun c _ => congrFun h c

theorem minimal_minor (t : Params ι β K) (i : Option ι) :
    ∃ e : Rows τ d ↪ Cols τ d, spec (table τ d t) (fullMinor e) ≠ 0 ∧
      ∑ u, (if (e u).1 = i then 1 else 0) ≤ intersection τ d i := by
  let S := fun k => labels (d (remaining i k))
  have hb : Bounds τ (critical τ d) S := by
    intro j
    simp only [occupied,S,labels_mult,critical]
    rw [sum_degree d i j]
    omega
  obtain ⟨T,hT,ht⟩ := grid_tests τ t (remaining i) _ S le_rfl hb
  have hs : T.card ≤ intersection τ d i := hT.trans_eq (grid_size τ (d ∘ remaining i))
  choose z hz using (fun p : T => test_linear (τ := τ) (d := d) p.val)
  have hh (x : Rows τ d → K) (hx : ∀ c : Cols τ d, ¬c.1 = i →
      (x ᵥ* macaulay (table τ d t)) c = 0) (hx' : ∀ p, z p x = 0) : x = 0 := by
    apply row_zero
    refine ht _ (row_supported x) (fun k => split_annihilator t x (remaining i k) ?_) ?_
    · intro c hc
      exact hx c (hc ▸ remaining_ne i k)
    intro p hp
    exact (hz ⟨p,hp⟩ x).symm.trans (hx' ⟨p,hp⟩)
  obtain ⟨e,he,hc⟩ := choose_columns (macaulay (table τ d t)) (fun c => c.1 = i)
    z (full_rank t) hh
  rw [Fintype.card_coe] at hc
  exact ⟨e,by rw [minor_spec]; exact he,hc.trans hs⟩

end AlgebraicLifting.MultiResV8
