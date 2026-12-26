import CondensedApex.ProjectionReadout
import CondensedDeepExt.C3Flag

/-! Simultaneous selection of a nonnegligible open profile and a test
with square-summable weights, for an arbitrary linear functional on
the family of flag kernels. -/

noncomputable section
namespace CondensedApex.Projection
open Finset Module
open CondensedDeep CondensedDeep.Descent CondensedDeep.Newton CondensedDeep.Grass

variable {k l r z : ℕ}

theorem strong_transfer {q : ℝ} (hq : 2 ≤ q)
    (hz : z ≤ k) (hk : k ≤ l) (hl : l ≤ r) :
    |flag q (2*r) (2*k-z) l / flag q (2*r) k l| ≤ node q k z ^ r := by
  have hp : 1 < q := by linarith
  have hv : 0 < q := zero_lt_one.trans hp
  have h : 2*k-z = k+(k-z) := by omega
  rw [h]
  by_cases ht : k+(k-z) ≤ l
  · have h₀ := flag_positive hq hk (by omega : l ≤ 2*r)
    have h₁ := flag_positive hq ht (by omega : l ≤ 2*r)
    rw [abs_of_pos (div_pos h₁ h₀),flag_formula hq,prod_range_add,← flag_formula hq,
      mul_div_cancel_left₀ _ h₀.ne']
    calc
      _ ≤ ∏ _j ∈ range (k-z), (1/q^r) := by
        refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
        · have hi' : k+i < l := by have := mem_range.mp hi; omega
          exact (div_pos (sub_pos.mpr (pow_lt_pow_right₀ hp hi'))
            (sub_pos.mpr (pow_lt_pow_right₀ hp (show k+i < 2*r by omega)))).le
        have hi' : k+i < 2*r := by have := mem_range.mp hi; omega
        rw [div_le_div_iff₀ (sub_pos.mpr (pow_lt_pow_right₀ hp hi')) (by positivity),
          one_mul,sub_mul,← pow_add,← pow_add]
        exact sub_le_sub (pow_le_pow_right₀ hp.le (by omega))
          (pow_le_pow_right₀ hp.le (by omega))
      _ = _ := by
        have he : node q k z = 1 / q^(k-z) := by
          rw [node,div_eq_div_iff (by positivity) (by positivity),← pow_add,
            Nat.add_sub_of_le hz,one_mul]
        rw [he,prod_const,card_range,div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul,
          mul_comm r]
  rw [flag,base_zero q _ (not_le.mp ht),zero_div,zero_div,abs_zero]
  exact pow_nonneg (node_pos hq _ _).le _

def loss : ℕ → ℝ
  | 0 => 1
  | m+1 => loss m + bound m (m+1) + m * charge m * loss m

lemma loss_one (m : ℕ) : 1 ≤ loss m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [loss]
    have hm := zero_le_one.trans ih
    exact le_trans ih (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by unfold bound; positivity))
      (by unfold charge bound; positivity))

lemma loss_mono : Monotone loss := monotone_nat_of_le_succ fun m => by
  have hm := zero_le_one.trans (loss_one m)
  rw [loss]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by unfold bound; positivity))
    (by unfold charge bound; positivity)

variable {q : ℕ} [Fact q.Prime] {V ι : Type}
    [AddCommGroup V] [Module (ZMod q) V] [Fintype V]

def active (A : ι → ι → Module.End (ZMod q) V)
    (L : (ι → ι → ℝ) →ₗ[ℝ] ℝ) (r l : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ z ≤ l, |f z| ≤ node q l z ^ r) ∧ s < |L (mean (test A) l f)|

lemma descend_signal (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → ι → Module.End (ZMod q) V) (L : (ι → ι → ℝ) →ₗ[ℝ] ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (hm : ∀ k ≤ r, active A L r k s → |L (mean (test A) k (profile q k 0))| ≤ s)
    (hl : l ≤ r) (f : ℕ → ℝ) (hf : ∀ z ≤ l, |f z| ≤ node q l z ^ r) :
    |L (mean (test A) l f)| ≤ loss (l+1)*s := by
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  induction l using Nat.strong_induction_on generalizing f with
  | ind l ih =>
    by_cases ht : s < |L (mean (test A) l f)|
    · have hf' (z : ℕ) (hz : z ≤ l) : |f z| ≤ node q l z ^ l :=
        (hf z hz).trans (pow_le_pow_of_le_one (node_pos hp _ _).le (node_le hp hz) hl)
      obtain ⟨a,b,ha,hb,he⟩ := eliminate hp l 0 f hf'
      have ht' := hm l hl ⟨f,hf,ht⟩
      have hh : mean (test A) l f = a • mean (test A) l (profile q l 0) +
          ∑ k ∈ range l, b k • mean (test A) l (flag q l k) := by
        rw [mean_eliminate (test A) (test_le A l) f a b 0 he]
        ext i j
        simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
      rw [hh,map_add,map_sum,map_smul,smul_eq_mul,loss]
      have h₀ : 0 ≤ loss l := zero_le_one.trans (loss_one l)
      have h₁ : 0 ≤ charge l := by unfold charge bound; positivity
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add (mul_le_mul ha ht' (abs_nonneg _)
        (by unfold bound; positivity)) (abs_sum_le_sum_abs _ _)).trans ?_
      have he' (k : ℕ) (hk : k ∈ range l) :
          |L (b k • mean (test A) l (flag q l k))| ≤ charge l * (loss l * s) := by
        have hkl := mem_range.mp hk
        rw [map_smul,smul_eq_mul,abs_mul,CondensedDeepExt.C3Flag.transfer A hq hd hl hkl]
        refine mul_le_mul (hb k hkl) ?_ (abs_nonneg _) h₁
        refine le_trans (ih k hkl (hkl.le.trans hl) _
          (fun z hz => strong_transfer hp hz hkl.le hl)) ?_
        exact mul_le_mul_of_nonneg_right (loss_mono hkl) hs
      refine (add_le_add_right (sum_le_sum he') _).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      linarith only [mul_nonneg h₀ hs]
    exact (not_lt.mp ht).trans (le_mul_of_one_le_left hs (loss_one _))

theorem select_level (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → ι → Module.End (ZMod q) V) (L : (ι → ι → ℝ) →ₗ[ℝ] ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (ht : loss (r+1)*s < |L (mean (test A) r (fun z => if z = r then 1 else 0))|) :
    ∃ l ≤ r, active A L r l s ∧ s < |L (mean (test A) l (profile q l 0))| := by
  by_contra! hn
  refine ht.not_ge (descend_signal hq hd A L hs hn le_rfl _ ?_)
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  intro z _
  split
  next e => simp [e,node_last hp]
  rw [abs_zero]
  exact pow_nonneg (node_pos hp _ _).le _

end CondensedApex.Projection
