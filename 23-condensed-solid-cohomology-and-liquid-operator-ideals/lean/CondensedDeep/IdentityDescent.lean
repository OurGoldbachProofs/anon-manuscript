import CondensedDeep.IdentityElimination
import CondensedAnalytic.OperatorIdeals.C4GeomSum

/-! From flag transfer and costs of the monic profiles to the cost
of the top collision matrix. The loss is independent of the field. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
open Finset
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Descent
open Newton

variable {ι : Type}

def total (l : ℕ) (a b : ℝ) := 2 * (bound l (l+1)*a + (l:ℝ)^2 * (charge l*b))

def factor : ℕ → ℝ
  | 0 => 1
  | l+1 => factor l + total l 1 (factor l)

lemma total_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℕ) : 0 ≤ total l a b := by
  unfold total charge bound
  positivity

lemma factor_nn (l : ℕ) : 0 ≤ factor l := by
  induction l with
  | zero => rw [factor]; exact zero_le_one
  | succ l ih => rw [factor]; exact add_nonneg ih (total_nn zero_le_one ih l)

theorem factor_mono : Monotone factor :=
  monotone_nat_of_le_succ fun l => by
    rw [factor]
    exact le_add_of_nonneg_right (total_nn zero_le_one (factor_nn l) _)

lemma append_cost [Fintype ι] {M N : ι → ι → ℝ} {a b : ℝ}
    (hM : HalfCost M a) (hN : HalfCost N b) :
    HalfCost (fun i j => M i j + N i j) (2*(a+b)) := by
  have hm : HalfCost M (1*a) := by simpa only [one_mul] using hM
  have h := HalfCost.append (by norm_num : 0 < (1:ℝ)) hm hN
  rw [one_add_one_eq_two] at h
  exact h

lemma range_cost [Fintype ι] (l : ℕ) (M : ℕ → ι → ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hM : ∀ k < l, HalfCost (M k) a) :
    HalfCost (fun i j => ∑ k ∈ range l, M k i j) ((l:ℝ)^2*a) := by
  have h : ∀ k : Fin l, HalfCost (M k.val) a := fun k => hM _ k.isLt
  have hh := HalfCost.sum (M := fun k : Fin l => M k.val) ha h
  simp only [sum_range,Fintype.card_fin] at *
  exact hh

variable {α : ℕ → Type} [∀ l, Fintype (α l)]
  (t : ∀ l, α l → ι → ι → ℕ)

def mean (l : ℕ) (f : ℕ → ℝ) (i j : ι) :=
  (Fintype.card (α l):ℝ)⁻¹ * ∑ U, f (t l U i j)

lemma mean_eliminate {l : ℕ} {q : ℝ} (ht : ∀ U i j, t l U i j ≤ l)
    (f : ℕ → ℝ) (a : ℝ) (b : ℕ → ℝ) (m : ℕ)
    (he : ∀ z ≤ l, f z = a * profile q l m z + ∑ k ∈ range l, b k * flag q l k z) :
    mean t l f = (fun i j => a * mean t l (profile q l m) i j +
      ∑ k ∈ range l, b k * mean t l (flag q l k) i j) := by
  funext i j
  unfold mean
  simp_rw [fun U => he _ (ht U i j)]
  rw [sum_add_distrib,mul_add,← mul_sum,mul_left_comm]
  congr 1
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun k _ => by rw [← mul_sum,mul_left_comm]

variable [Fintype ι]

theorem step {q : ℝ} (hq : 2 ≤ q) (l m : ℕ)
    (ht : ∀ U i j, t l U i j ≤ l)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hprof : HalfCost (mean t l (profile q l m)) A)
    (hprev : ∀ k < l, HalfCost (mean t l (flag q l k)) B)
    (f : ℕ → ℝ) (hf : ∀ z ≤ l, |f z| ≤ node q l z ^ l) :
    HalfCost (mean t l f) (total l A B) := by
  obtain ⟨a,b,ha',hb',he⟩ := eliminate hq l m f hf
  rw [mean_eliminate t ht f a b m he]
  apply append_cost
  · exact (hprof.scale a).mono (mul_le_mul_of_nonneg_right ha' ha)
  refine range_cost l (fun k i j => b k * mean t l (flag q l k) i j)
    (by unfold charge bound; positivity) ?_
  intro k hk
  exact ((hprev k hk).scale (b k)).mono (mul_le_mul_of_nonneg_right (hb' k hk) hb)

theorem descend {q : ℝ} (hq : 2 ≤ q) (r : ℕ) (m : ℕ → ℕ)
    (ht : ∀ l ≤ r, ∀ U i j, t l U i j ≤ l)
    {A : ℝ} (ha : 0 ≤ A)
    (hprof : ∀ l ≤ r, HalfCost (mean t l (profile q l (m l))) A)
    (hflag : ∀ l ≤ r, ∀ k < l, ∃ g : ℕ → ℝ,
      (∀ z ≤ k, |g z| ≤ node q k z ^ k) ∧
        mean t l (flag q l k) = mean t k g)
    (f : ℕ → ℝ) (hf : ∀ z ≤ r, |f z| ≤ node q r z ^ r) :
    HalfCost (mean t r f) (factor (r+1)*A) := by
  induction r using Nat.strong_induction_on generalizing f with
  | ind r ih =>
    have hp (k : ℕ) (hk : k < r) : HalfCost (mean t r (flag q r k)) (factor r * A) := by
      obtain ⟨g,hg,he⟩ := hflag r le_rfl k hk
      rw [he]
      exact (ih k hk (fun l hl => ht l (hl.trans hk.le))
        (fun l hl => hprof l (hl.trans hk.le))
        (fun l hl => hflag l (hl.trans hk.le)) g hg).mono
          (mul_le_mul_of_nonneg_right (factor_mono hk) ha)
    refine (step t hq r (m r) (ht r le_rfl) ha (mul_nonneg (factor_nn _) ha)
      (hprof r le_rfl) hp f hf).mono ?_
    rw [factor,add_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (factor_nn _) ha) ?_
    unfold total
    exact le_of_eq (by ring)

theorem collision {q : ℝ} (hq : 2 ≤ q) (r : ℕ) (m : ℕ → ℕ)
    (ht : ∀ l ≤ r, ∀ U i j, t l U i j ≤ l)
    {A : ℝ} (ha : 0 ≤ A)
    (hprof : ∀ l ≤ r, HalfCost (mean t l (profile q l (m l))) A)
    (hflag : ∀ l ≤ r, ∀ k < l, ∃ g : ℕ → ℝ,
      (∀ z ≤ k, |g z| ≤ node q k z ^ k) ∧
        mean t l (flag q l k) = mean t k g) :
    HalfCost (mean t r (fun z => if z = r then 1 else 0)) (factor (r+1)*A) := by
  refine descend t hq r m ht ha hprof hflag _ ?_
  intro z _
  split
  next e => simp [e,node_last hq]
  rw [abs_zero]
  exact pow_nonneg (node_pos hq _ _).le _

end CondensedDeep.Descent
