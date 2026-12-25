import CondensedDeep.IdentityNewton

/-! A monic, truncated kernel profile eliminates the highest-dimensional
flag. All coefficients are bounded uniformly in the field size. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
open Finset
namespace CondensedDeep.Newton

variable {q : ℝ} {l m k i t : ℕ}

def roots (q : ℝ) (l m i : ℕ) := if i < m then 0 else node q l (i+1)

def profile (q : ℝ) (l m t : ℕ) :=
  ∏ i ∈ range l, (node q l t - roots q l m i)

def flag (q : ℝ) (l k t : ℕ) := base q l k (node q l t) / base q l k 1

def charge (l : ℕ) := bound l (l+1) * (1+2^l)

lemma roots_mem (hq : 2 ≤ q) (m : ℕ) (hi : i < l) :
    0 ≤ roots q l m i ∧ roots q l m i ≤ 1 := by
  unfold roots
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨(node_pos hq _ _).le,node_le hq hi⟩

lemma profile_zero (q : ℝ) (ht : m < t) (ht' : t ≤ l) : profile q l m t = 0 := by
  cases t with
  | zero => omega
  | succ i =>
    apply prod_eq_zero (mem_range.mpr (show i < l by omega))
    simp [roots,show ¬i < m by omega]

lemma profile_split (q : ℝ) (hm : m ≤ l) (t : ℕ) :
    profile q l m t = node q l t ^ m *
      ∏ i ∈ Ico m l, (node q l t - node q l (i+1)) := by
  have he : range m = Ico 0 m := by ext; simp
  have hf : range l = Ico 0 l := by ext; simp
  rw [profile,hf,← prod_Ico_consecutive _ (Nat.zero_le m) hm,← he]
  congr 1
  · have hu (i) (hi : i ∈ range m) : node q l t - roots q l m i = node q l t := by
      simp [roots,mem_range.mp hi]
    rw [prod_congr rfl hu,prod_const,card_range]
  exact prod_congr rfl fun _ hi => by simp [roots,not_lt.mpr (mem_Ico.mp hi).1]

lemma profile_bound (hq : 2 ≤ q) (hm : m ≤ l) (ht : t ≤ m) :
    |profile q l m t| ≤ node q l t ^ m * ∏ i ∈ Ico m l, node q l (i+1) := by
  rw [profile_split q hm,abs_mul,abs_of_pos (pow_pos (node_pos hq _ _) _),abs_prod]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (node_pos hq _ _) _).le
  refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (node_mono hq l (ht.trans ((mem_Ico.mp hi).1.trans (Nat.le_succ i)))))]
  exact sub_le_self _ (node_pos hq _ _).le

lemma base_one (hq : 2 ≤ q) (hk : k ≤ l) :
    0 < base q l k 1 ∧ base q l k 1 ≤ 1 := by
  have ha (i) (hi : i ∈ range k) : 0 < 1 - node q l i := by
    have h := separated hq l ((mem_range.mp hi).trans_le hk)
    rw [node_last hq] at h
    linarith
  exact ⟨prod_pos ha,prod_le_one₀ (fun _ hi => (ha _ hi).le)
    (fun i _ => sub_le_self _ (node_pos hq _ _).le)⟩

lemma flag_formula (hq : 2 ≤ q) (l k t : ℕ) :
    flag q l k t = ∏ i ∈ range k, (q^t-q^i)/(q^l-q^i) := by
  have hp : 0 < q := by linarith
  rw [flag,base,base,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [node,node,← sub_div,← div_self (by positivity : q^l ≠ 0),← sub_div,
    div_div_div_cancel_right₀ (by positivity)]

/-- Multiply one Newton expansion by a monic linear factor. -/
theorem multiply (q : ℝ) (l k : ℕ) (c : ℕ → ℝ) (r z : ℝ) :
    (∑ i ∈ range (k+1), c i * base q l i z) * (z-r) =
      ∑ i ∈ range (k+2),
        ((if i < k+1 then c i * (node q l i - r) else 0) +
          (if 0 < i then c (i-1) else 0)) * base q l i z := by
  simp_rw [add_mul,sum_add_distrib]
  have h₁ :
      (∑ i ∈ range (k+2), (if i < k+1 then c i * (node q l i - r) else 0) * base q l i z)
      = ∑ i ∈ range (k+1), c i * (node q l i - r) * base q l i z := by
    rw [sum_range_succ]
    simp only [lt_self_iff_false,ite_false,zero_mul,add_zero]
    exact sum_congr rfl fun _ hi => by rw [ite_eq_left (mem_range.mp hi)]
  have h₂ :
      (∑ i ∈ range (k+2), (if 0 < i then c (i-1) else 0) * base q l i z)
      = ∑ i ∈ range (k+1), c i * base q l (i+1) z := by
    rw [sum_range_succ']
    simp
  rw [h₁,h₂,← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [base_succ]
  ring

theorem product_expansion (hq : 2 ≤ q) (l m k : ℕ) (hk : k ≤ l) :
    ∃ c : ℕ → ℝ, c k = 1 ∧ (∀ i ≤ k, |c i| ≤ 2^k) ∧
      ∀ z, (∏ i ∈ range k, (z - roots q l m i)) =
        ∑ i ∈ range (k+1), c i * base q l i z := by
  induction k with
  | zero =>
    exact ⟨fun _ => 1,rfl,fun _ _ => by simp,fun _ => by simp [base]⟩
  | succ k ih =>
    obtain ⟨c,ht,hb,he⟩ := ih (by omega)
    let r := roots q l m k
    let d (i : ℕ) := (if i < k+1 then c i * (node q l i - r) else 0) +
          (if 0 < i then c (i-1) else 0)
    refine ⟨d,by simp [d,ht],?_,?_⟩
    · intro i hi
      have h₁ : |if i < k+1 then c i * (node q l i - r) else 0| ≤ 2^k := by
        split
        next hii =>
          have hr : 0 ≤ r ∧ r ≤ 1 := roots_mem hq m hk
          have hn := node_le hq (hi.trans hk)
          have hn₀ := node_pos hq l i
          rw [abs_mul]
          exact (mul_le_mul (hb i (by omega)) (show |node q l i-r| ≤ 1 by
            rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by positivity)).trans_eq
              (mul_one _)
        simp
      have h₂ : |if 0 < i then c (i-1) else 0| ≤ 2^k := by
        split
        · exact hb _ (by omega)
        simp
      exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [pow_succ,mul_two]))
    intro z
    rw [prod_range_succ,he]
    exact multiply q l k c r z

theorem eliminate (hq : 2 ≤ q) (l m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ t ≤ l, |f t| ≤ node q l t ^ l) :
    ∃ (a : ℝ) (b : ℕ → ℝ), |a| ≤ bound l (l+1) ∧
      (∀ k < l, |b k| ≤ charge l) ∧
      ∀ t ≤ l, f t = a * profile q l m t + ∑ k ∈ range l, b k * flag q l k t := by
  obtain ⟨c,hc,he⟩ := interpolate hq l f hf (l+1) le_rfl
  obtain ⟨u,ht,hu,hh⟩ := product_expansion hq l m l le_rfl
  let b (k : ℕ) := (c k - c l * u k) * base q l k 1
  have ha (k : ℕ) (hk : k ≤ l) : |c k| ≤ bound l (l+1) :=
    (hc k (Nat.lt_succ_of_le hk)).trans (mul_le_of_le_one_right
      (zero_le_one.trans (bound_one _ _)) (weight_le hq _ _))
  refine ⟨c l,b,ha _ le_rfl,?_,?_⟩
  · intro k hk
    rw [show b k = _ from rfl,abs_mul,abs_of_pos (base_one hq hk.le).1]
    refine (mul_le_of_le_one_right (abs_nonneg _) (base_one hq hk.le).2).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,charge,mul_add,mul_one]
    exact add_le_add (ha _ hk.le)
      (mul_le_mul (ha _ le_rfl) (hu _ hk.le) (abs_nonneg _) (zero_le_one.trans (bound_one _ _)))
  intro t ht'
  rw [he t (Nat.lt_succ_of_le ht'),profile,hh,sum_range_succ,sum_range_succ,ht,one_mul]
  have hs (k : ℕ) (hk : k ∈ range l) :
      b k * flag q l k t = c k * base q l k (node q l t) -
        c l * (u k * base q l k (node q l t)) := by
    have hp := (base_one hq (mem_range.mp hk).le).1
    unfold b flag
    field_simp
  rw [sum_congr rfl hs,sum_sub_distrib,← mul_sum]
  ring

end CondensedDeep.Newton
