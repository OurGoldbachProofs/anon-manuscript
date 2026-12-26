import AlgebraicLifting.Ehrhart.Box

/-! The height slices of a free affine semigroup give a shifted binomial
polynomial.  Its first few zero values account for the lower cutoff. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open Polynomial
variable {β : Type} [Fintype β]

def partsEquiv (β : Type) [Fintype β] (n : ℕ) : Sym β n ≃ Parts β n := by
  classical
  refine (Sym.equivNatSum β n).trans (Finsupp.equivFunOnFinite.subtypeEquiv
    (q := fun f : β → ℕ => (∑ i, (f i : ℤ)) = n) ?_)
  intro p
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp
  exact_mod_cast Iff.rfl

theorem parts_empty {k : ℤ} (hk : k < 0) : IsEmpty (Parts β k) := by
  refine ⟨fun y => hk.not_ge ?_⟩
  rw [← y.property]
  exact sum_nonneg fun i _ => Int.natCast_nonneg _

instance (k : ℤ) : Finite (Parts β k) := by
  classical
  by_cases hk : k < 0
  · let _ := parts_empty (β := β) hk
    infer_instance
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
  exact Finite.of_equiv _ (partsEquiv β n)

theorem parts_card {m : ℕ} (h : Fintype.card β = m+1) {k : ℤ} (hk : 0 ≤ k + m) :
    Nat.card (Parts β k) = (k + m).toNat.choose m := by
  classical
  by_cases hneg : k < 0
  · let _ := parts_empty (β := β) hneg
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
  rw [← Nat.card_congr (partsEquiv β n),Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,h,
    show m + 1 + n - 1 = n + m by omega,Nat.choose_symm_add]
  congr 1

/-- Contribution of one fundamental-box point at height h. -/
def shell (m : ℕ) (h : ℤ) : ℝ[X] :=
  (descPochhammer ℝ m).comp (X + C ((m : ℝ) - h)) * C (m.factorial : ℝ)⁻¹

theorem shell_degree (m : ℕ) (h : ℤ) : (shell m h).natDegree ≤ m := by
  apply (natDegree_mul_C_le _ _).trans
  rw [natDegree_comp,natDegree_X_add_C,descPochhammer_natDegree,mul_one]

theorem shell_eval {m : ℕ} (h : Fintype.card β = m+1) {y : ℤ} {t : ℕ}
    (hy : y ≤ (t : ℤ) + m) :
    (shell m y).eval (t : ℝ) = (Nat.card (Parts β ((t : ℤ) - y)) : ℝ) := by
  rw [parts_card h (by omega),Nat.cast_choose_eq_descPochhammer_div,shell,eval_mul,eval_comp,
    eval_add,eval_X,eval_C,eval_C,div_eq_mul_inv]
  rw [show (((t : ℤ) - y + m).toNat : ℝ) = (t : ℝ) + (m-y) by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring]

theorem shell_reflect (m : ℕ) (y : ℤ) (t : ℝ) :
    (shell m y).eval (-t) = (-1 : ℝ)^m * (shell m (m + 1 - y)).eval t := by
  simp only [shell,eval_mul,eval_comp,eval_add,eval_X,eval_C,Int.cast_sub,Int.cast_add,
    Int.cast_natCast,Int.cast_one]
  rw [descPochhammer_eval_eq_ascPochhammer,
    show -t + (m - (y : ℝ)) - m + 1 = -(t + (m - (m + 1 - (y : ℝ)))) by ring,
    ascPochhammer_eval_neg_eq_descPochhammer,mul_assoc]

variable {ι : Type} [Fintype ι] (F : Frame β ι) {v : β → ℝ}

instance frameBoxFintype (v : β → ℝ) : Fintype (F.Box v) := Fintype.ofFinite _

/-- Polynomial of a half-open simplex with its prescribed facet signs. -/
def Frame.poly (v : β → ℝ) : ℝ[X] :=
  ∑ y : F.Box v, shell (Fintype.card ι) y.val.1

theorem Frame.poly_degree (v : β → ℝ) : (F.poly v).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => shell_degree _ _

theorem Frame.slice_card (hv : ∀ i, v i ≠ 0) (t : ℕ) :
    Nat.card (F.Slice v t) =
      ∑ y : F.Box v, Nat.card (Parts β ((t : ℤ) - y.val.1)) := by
  rw [← Nat.card_congr (F.split hv t).some,Nat.card_sigma]

theorem Frame.eval_closed (hv : ∀ i, v i ≠ 0) (hp : ∃ i, 0 < v i) (t : ℕ) :
    (F.poly v).eval (t : ℝ) = (Nat.card (F.Slice v t) : ℝ) := by
  rw [Frame.poly,eval_finsetSum,F.slice_card hv,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  exact shell_eval F.size (by have := F.box_bound hp y; omega)

theorem Frame.eval_negative (hv : ∀ i, v i ≠ 0) {t : ℕ} (ht : 0 < t) :
    (F.poly v).eval (-(t : ℝ)) = (-1 : ℝ)^Fintype.card ι * Nat.card (F.Slice (-v) t) := by
  rw [Frame.poly,eval_finsetSum,F.slice_card (v := -v) (fun i => neg_ne_zero.mpr (hv i)),
    Nat.cast_sum,mul_sum]
  apply Fintype.sum_equiv (F.opposite v)
  intro y
  rw [shell_reflect,F.opposite_height]
  congr 1
  exact shell_eval F.size (by have := F.box_nonneg y; omega)

end AlgebraicLifting.Ehrhart
