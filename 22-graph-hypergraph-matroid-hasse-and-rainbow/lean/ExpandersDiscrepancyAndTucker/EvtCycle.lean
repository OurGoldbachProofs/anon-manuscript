module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Basic
public import ExpandersDiscrepancyAndTucker.WalkSweep

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

open ExpandersDiscrepancyAndTucker.Walk
open Real
namespace Cycle

variable (n : ℕ) [NeZero n]

def walk : Chain (ZMod n) where
  w i j := ((if i + 1 = j then 1 else 0) + (if j + 1 = i then 1 else 0)) / 2
  nn := by intro i j; split_ifs <;> norm_num
  sym := by intro i j; rw [add_comm]
  row := by
    intro i
    simp [← sum_div, sum_add_distrib, show ∀ j : ZMod n, j + 1 = i ↔ j = i-1 from fun _ => eq_sub_iff_add_eq.symm]

theorem walkStep (x : ZMod n → ℝ) (i : ZMod n) :
    (walk n).step x i = (x (i+1) + x (i-1)) / 2 := by
  simp [Chain.step, walk, div_mul_eq_mul_div, ← sum_div, add_mul, ite_mul, sum_add_distrib,
    show ∀ j : ZMod n, j + 1 = i ↔ j = i-1 from fun _ => eq_sub_iff_add_eq.symm]

theorem flowInside (s : Finset (ZMod n)) :
    (walk n).flow s s = (#(s.filter fun i => i + 1 ∈ s) : ℝ) := by
  rw [Chain.flow_sum]
  let f (i j : ZMod n) : ℝ := if i + 1 = j then 1 else 0
  change (∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) / 2) = _
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  have he : (∑ i ∈ s, ∑ j ∈ s, f i j) = (#(s.filter fun i => i + 1 ∈ s) : ℝ) := by
    simp [f]
  rw [he]
  ring

theorem flowOutside (s : Finset (ZMod n)) :
    (walk n).flow s sᶜ = (#(s.filter fun i => i + 1 ∉ s) : ℝ) := by
  have he : (walk n).flow s s + (walk n).flow s sᶜ = (s.card : ℝ) := by
    simp only [Chain.flow_sum, ← sum_add_distrib, sum_add_sum_compl, Chain.row]
    simp
  rw [flowInside] at he
  have hc := card_filter_add_card_filter_not (s := s) (fun i => i + 1 ∈ s)
  have hr : (#(s.filter fun i => i + 1 ∈ s) : ℝ) + #(s.filter fun i => i + 1 ∉ s) =
      s.card := by exact_mod_cast hc
  linarith

theorem crossing (s : Finset (ZMod n)) (hs : s.Nonempty)
    (ht : 2 * s.card ≤ n) : 1 ≤ (walk n).flow s sᶜ := by
  rw [flowOutside]
  suffices h : (s.filter fun i => i+1 ∉ s).Nonempty from by exact_mod_cast card_pos.2 h
  by_contra! h
  have hstep (i : ZMod n) (hi : i ∈ s) : i+1 ∈ s := by
    by_contra hi'
    have : i ∈ s.filter (fun j => j+1 ∉ s) := mem_filter.2 ⟨hi,hi'⟩
    simp [h] at this
  obtain ⟨a,ha⟩ := hs
  have hk (k : ℕ) : a + k ∈ s := by
    induction k with
    | zero => simpa
    | succ k ih => simpa [add_assoc] using hstep _ ih
  have hu : s = univ := eq_univ_of_forall fun b => by
    simpa [ZMod.natCast_zmod_val] using hk (b-a).val
  rw [hu, card_univ, ZMod.card] at ht
  have := NeZero.ne n
  omega

def arc : Finset (ZMod n) := (range (n/2)).image Nat.cast

theorem inArc (i : ZMod n) : i ∈ arc n ↔ i.val < n/2 := by
  simp only [arc, mem_image, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hj
  · exact fun hi => ⟨i.val,hi,ZMod.natCast_zmod_val i⟩

omit [NeZero n] in
theorem arcSize : #(arc n) = n/2 := by
  rw [arc, card_image_of_injOn, card_range]
  intro a ha b hb he
  rw [mem_coe,mem_range] at ha hb
  have h := congrArg (ZMod.val (n := n)) he
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show a < n by omega),
    Nat.mod_eq_of_lt (show b < n by omega)] at h

theorem arcCut (hn : 2 ≤ n) : (walk n).flow (arc n) (arc n)ᶜ ≤ 1 := by
  let : Fact (1 < n) := ⟨hn⟩
  rw [flowOutside]
  have hs : ((arc n).filter fun i => i+1 ∉ arc n) ⊆ {((n/2 - 1 : ℕ) : ZMod n)} := by
    intro i hi
    rw [mem_filter,inArc,inArc,ZMod.val_add,ZMod.val_one, Nat.mod_eq_of_lt
      (show i.val + 1 < n by omega)] at hi
    rw [mem_singleton, ← ZMod.natCast_zmod_val i, show i.val = n/2 - 1 by omega]
  exact_mod_cast (card_le_card hs).trans (card_singleton _).le

theorem conductanceExact (hn : 2 ≤ n) :
    (walk n).conductance = 1 / ((n/2 : ℕ) : ℝ) := by
  let : Fact (1 < n) := ⟨hn⟩
  have hp : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast show 0 < n/2 by omega
  apply le_antisymm
  · have h := (walk n).cut_attained (arc n) (by rw [ZMod.card, arcSize]; omega)
    rw [arcSize] at h
    exact (le_div_iff₀ hp).2 (h.trans (arcCut n hn))
  · apply le_csSup (walk n).cut_bdd
    intro s hs
    rw [ZMod.card] at hs
    rcases s.eq_empty_or_nonempty with he | he
    · simpa [he] using (walk n).zero_cut s (by rwa [ZMod.card])
    apply le_trans _ (crossing n s he hs)
    rw [one_div, inv_mul_le_iff₀ hp, mul_one]
    exact_mod_cast show s.card ≤ n/2 by omega

def theta := 2 * π / n
def angle (i : ZMod n) := i.val * theta n
def wave (i : ZMod n) := cos (angle n i)

theorem angleStep (hn : 2 ≤ n) (i : ZMod n) :
    angle n (i+1) = angle n i + theta n ∨ angle n (i+1) = angle n i + theta n - 2*π := by
  let : Fact (1 < n) := ⟨hn⟩
  unfold angle
  have h := i.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  by_cases hs : i.val + 1 < n
  · left; rw [Nat.mod_eq_of_lt hs]; push_cast; ring
  · right
    rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.cast_zero, zero_mul]
    have hv : (i.val : ℝ) + 1 = n := by exact_mod_cast show i.val+1 = n by omega
    have hp : (n:ℝ) ≠ 0 := by positivity
    rw [← add_one_mul, hv, theta, mul_div_cancel₀ _ hp, sub_self]

theorem waveEig (hn : 2 ≤ n) (i : ZMod n) :
    (walk n).step (wave n) i = cos (theta n) * wave n i := by
  have fw : wave n (i+1) = cos (angle n i + theta n) := by
    unfold wave
    rcases angleStep n hn i with h|h
    · rw [h]
    · rw [h,cos_sub_two_pi]
  have bw : wave n (i-1) = cos (angle n i - theta n) := by
    unfold wave
    have h := angleStep n hn (i-1)
    rw [sub_add_cancel] at h
    rcases h with h|h
    · rw [h,add_sub_cancel_right]
    · rw [h,show angle n (i-1) + theta n - 2*π - theta n = angle n (i-1) - 2*π by ring,
        cos_sub_two_pi]
  rw [walkStep,fw,bw,cos_add,cos_sub,wave]
  ring

theorem waveUpper (hn : 2 ≤ n) : (walk n).gap ≤ 1 - cos (theta n) := by
  let : Fact (1 < n) := ⟨hn⟩
  have hθ : cos (theta n) < 1 := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hu : theta n ≤ π := by
      rw [theta, div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left h pi_pos.le
    simpa using cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hu (by unfold theta; positivity)
  have hm : (∑ i, wave n i) = 0 := by
    have h := (walk n).balance (wave n)
    simp only [waveEig n hn, ← mul_sum] at h
    exact (mul_eq_zero.1 (show (cos (theta n)-1) * (∑ i, wave n i) = 0 by linarith)).resolve_left
      (sub_lt_zero.2 hθ).ne
  have hs : 0 < Walk.size (wave n) := by
    apply sum_pos'
    · exact fun _ _ => sq_nonneg _
    · exact ⟨0,mem_univ _,by simp [wave,angle]⟩
  have h := (walk n).gap_attained (wave n) hm
  have he : dot (wave n) ((walk n).step (wave n)) = cos (theta n) * Walk.size (wave n) := by
    simp only [dot,Walk.size,waveEig n hn,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [Chain.energy,he] at h
  apply (mul_le_mul_iff_left₀ hs).1
  linarith

theorem gapUpper (hn : 2 ≤ n) : (walk n).gap ≤ 2 * π^2 / n^2 := by
  refine (waveUpper n hn).trans ?_
  let a := π / n
  have h : sin a ^ 2 ≤ a ^ 2 := by
    rw [sq_le_sq, abs_of_pos (show 0 < a by unfold a; positivity)]
    exact abs_sin_le_abs.trans_eq (abs_of_pos (by unfold a; positivity))
  rw [show theta n = 2*a by unfold theta a; ring, cos_two_mul']
  have h' : 2 * π^2 / (n:ℝ)^2 = 2*a^2 := by unfold a; ring
  rw [h']
  linarith [sin_sq_add_cos_sq a]

theorem scaling (hn : 2 ≤ n) :
    (walk n).conductance = 1 / ((n/2 : ℕ) : ℝ) ∧
    2 / (n:ℝ) ≤ (walk n).conductance ∧ (walk n).conductance ≤ 3 / (n:ℝ) ∧
    2 / (n:ℝ)^2 ≤ (walk n).gap ∧ (walk n).gap ≤ 2 * π^2 / (n:ℝ)^2 := by
  let : Fact (1 < n) := ⟨hn⟩
  have hp : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast show 0 < n/2 by omega
  have hlow : 2 / (n:ℝ) ≤ (walk n).conductance := by
    rw [conductanceExact n hn, div_le_div_iff₀ (by positivity) hp, one_mul]
    exact_mod_cast show 2 * (n/2) ≤ n by omega
  refine ⟨conductanceExact n hn, hlow, ?_, ?_, gapUpper n hn⟩
  · rw [conductanceExact n hn, div_le_div_iff₀ hp (by positivity), one_mul]
    exact_mod_cast show n ≤ 3*(n/2) by omega
  · have hgap : (walk n).conductance ^ 2 / 2 ≤ (walk n).gap :=
      le_csSup (walk n).gap_bdd ((walk n).sweep_gap (walk n).cut_attained
        (le_trans (by positivity) hlow))
    have h := pow_le_pow_left₀ (by positivity) hlow 2
    rw [div_pow, show (2:ℝ)^2 = 2 + 2 by norm_num, add_div] at h
    linarith

end Cycle

end ExpandersDiscrepancyAndTucker.Events
