module
public import BooleanFourierAndSunflowers.CubeRusso

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}


variable {m w : ℕ}

/-- Split a word into m blocks of width w. -/
def blocks (m w : ℕ) : Point (m*w) ≃ (Fin m → Point w) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem weight_blocks (x : Point (m*w)) (p : ℝ) :
    cubeWeight x p = ∏ i, cubeWeight (blocks m w x i) p := by
  unfold cubeWeight
  rw [← finProdFinEquiv.prod_comp (fun j => bitWeight (x j) p),Fintype.prod_prod_type]
  rfl

theorem probAvg_blocks (g : Fin m → Signal w) (p : ℝ) :
    probAvg (fun x => ∏ i, g i (blocks m w x i)) p = ∏ i, probAvg (g i) p := by
  unfold probAvg
  simp only [weight_blocks (w := w) (m := m),← prod_mul_distrib]
  rw [Fintype.prod_sum (fun i y => g i y * cubeWeight y p)]
  exact (blocks m w).sum_comp (fun y => ∏ i, g i (y i) * cubeWeight (y i) p)

def fullRow (w : ℕ) : Point w := fun _ => true

def tribes (m w : ℕ) (x : Point (m*w)) : Bool :=
  if ∃ i, blocks m w x i = fullRow w then true else false

theorem tribes_true {x : Point (m*w)} :
    tribes m w x = true ↔ ∃ i, ∀ j : Fin w, x (finProdFinEquiv (i,j)) = true := by
  simp [tribes,funext_iff,blocks,fullRow]

theorem tribes_monotone (m w : ℕ) : Monotone (tribes m w) := by
  intro x y hxy
  cases hx : tribes m w x
  · exact Bool.false_le _
  obtain ⟨i,hi⟩ := tribes_true.mp hx
  have hy : tribes m w y = true := by
    apply tribes_true.mpr
    exact ⟨i, fun j => le_antisymm (Bool.le_true _) ((hi j).symm.le.trans (hxy _))⟩
  exact hy.ge

def rowFail (y : Point w) : ℝ := if y = fullRow w then 0 else 1

theorem rowFail_probability (w : ℕ) (p : ℝ) : probAvg (rowFail (w := w)) p = 1-p^w := by
  have hw (y : Point w) :
      rowFail y * cubeWeight y p =
        1 * cubeWeight y p - if y = fullRow w then cubeWeight y p else 0 := by
    by_cases h : y = fullRow w <;> simp [h,rowFail]
  unfold probAvg
  simp only [hw,sum_sub_distrib,Fintype.sum_ite_eq']
  rw [show (∑ y : Point w, 1 * cubeWeight y p) = 1 from probAvg_one w p]
  simp [cubeWeight,fullRow,bitWeight]

theorem tribes_failure (x : Point (m*w)) :
    1 - event (tribes m w) x = ∏ i, rowFail (blocks m w x i) := by
  by_cases hx : ∃ i, blocks m w x i = fullRow w
  · obtain ⟨i,hi⟩ := hx
    have ht : tribes m w x = true := by unfold tribes; exact ite_eq_left ⟨i,hi⟩
    rw [prod_eq_zero (mem_univ i) (by simp [rowFail,hi])]
    simp [event,ht]
  · have ht : tribes m w x = false := by unfold tribes; exact ite_eq_right hx
    push Not at hx
    rw [prod_eq_one (fun i _ => by simp [rowFail,hx i])]
    simp [event,ht]

theorem tribes_probability (m w : ℕ) (p : ℝ) :
    probAvg (event (tribes m w)) p = 1 - (1-p^w)^m := by
  have he := probAvg_blocks (fun _ : Fin m => rowFail (w := w)) p
  simp only [rowFail_probability,prod_const,card_fin] at he
  rw [show (fun x => ∏ i, rowFail (blocks m w x i)) =
    (fun x => 1 - event (tribes m w) x) from funext (fun x => (tribes_failure x).symm)] at he
  have hb : probAvg (fun x => 1 - event (tribes m w) x) p =
      1 - probAvg (event (tribes m w)) p := by
    simp only [probAvg,sub_mul,sum_sub_distrib]
    rw [show (∑ x : Point (m*w), 1 * cubeWeight x p) = 1 from probAvg_one _ _]
  rw [hb] at he
  linarith only [he]

theorem blocks_flip_same (x : Point (m*w)) (i : Fin m) (j : Fin w) :
    blocks m w (flip (finProdFinEquiv (i,j)) x) i = flip j (blocks m w x i) := by
  funext k
  change (if finProdFinEquiv (i,k) = finProdFinEquiv (i,j) then _ else _) = _
  simp [flip, blocks]

theorem blocks_flip_other (x : Point (m*w)) {i k : Fin m} (j : Fin w) (h : k ≠ i) :
    blocks m w (flip (finProdFinEquiv (i,j)) x) k = blocks m w x k := by
  funext l
  change (if finProdFinEquiv (k,l) = finProdFinEquiv (i,j) then _ else _) = _
  simp [h,blocks]

theorem fullRow_ne_flip (j : Fin w) : fullRow w ≠ flip j (fullRow w) := by
  intro he
  have h := congrFun he j
  simp [fullRow,flip] at h

def pivotalRow (j : Fin w) (y : Point w) : ℝ :=
  (if y = fullRow w then 1 else 0) + (if y = flip j (fullRow w) then 1 else 0)

theorem pivotalRow_probability (j : Fin w) (p : ℝ) :
    probAvg (pivotalRow j) p = p^(w-1) := by
  have hw : cubeWeight (flip j (fullRow w)) p = (1-p)*p^(w-1) := by
    unfold cubeWeight
    rw [← mul_prod_erase _ _ (mem_univ j)]
    have hprod : (∏ k ∈ univ.erase j, bitWeight (flip j (fullRow w) k) p) =
        ∏ _k ∈ univ.erase j, p := by
      exact prod_congr rfl fun k hk => by simp [bitWeight,flip,(mem_erase.mp hk).1,fullRow]
    rw [hprod,prod_const,card_erase_of_mem (mem_univ j),card_fin]
    simp [bitWeight,flip,fullRow]
  have hp : cubeWeight (fullRow w) p = p*p^(w-1) := by
    simp only [cubeWeight,bitWeight,fullRow,ite_true,prod_const,card_fin]
    rw [← pow_succ',Nat.sub_add_cancel (Fin.pos j)]
  unfold probAvg pivotalRow
  simp only [add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,Fintype.sum_ite_eq',hw,hp]
  ring


theorem pivotal_failure_sq (f : Point n → Bool) (i : Fin n) (x : Point n) :
    pivotal f i x = ((1 - event f x) - (1 - event f (flip i x)))^2 := by
  cases hx : f x <;> cases hy : f (flip i x) <;> norm_num [event,pivotal,hx,hy]

theorem rowFail_diff (j : Fin w) (y : Point w) :
    (rowFail y - rowFail (flip j y))^2 = pivotalRow j y := by
  have he : flip j y = fullRow w ↔ y = flip j (fullRow w) :=
    ⟨fun h => by rw [← h, flip_flip], fun h => by rw [h,flip_flip]⟩
  by_cases h : y = fullRow w
  · rw [h]
    norm_num [pivotalRow,rowFail,fullRow_ne_flip j,(fullRow_ne_flip j).symm]
  unfold rowFail pivotalRow
  by_cases h' : y = flip j (fullRow w) <;> simp only [he,h,h'] <;> norm_num [(fullRow_ne_flip j).symm]

def blockTest (i : Fin m) (j : Fin w) (k : Fin m) (y : Point w) :=
  if k = i then pivotalRow j y else rowFail y

theorem tribes_pivotal (x : Point (m*w)) (i : Fin m) (j : Fin w) :
    pivotal (tribes m w) (finProdFinEquiv (i,j)) x =
      ∏ k, blockTest i j k (blocks m w x k) := by
  let y := flip (finProdFinEquiv (i,j)) x
  let q (z : Point (m*w)) (k : Fin m) := rowFail (blocks m w z k)
  have he : (∏ k ∈ univ.erase i, q y k) = ∏ k ∈ univ.erase i, q x k :=
    prod_congr rfl fun k hk => congrArg rowFail (blocks_flip_other x j (mem_erase.mp hk).1)
  have hb : (∏ k ∈ univ.erase i, blockTest i j k (blocks m w x k)) =
      ∏ k ∈ univ.erase i, q x k :=
    prod_congr rfl fun k hk => by simp [blockTest,(mem_erase.mp hk).1,q]
  have hs : (∏ k ∈ univ.erase i, q x k)^2 = ∏ k ∈ univ.erase i, q x k := by
    rw [← prod_pow]
    apply prod_congr rfl
    intro k _
    unfold q rowFail
    split <;> norm_num
  rw [pivotal_failure_sq,tribes_failure,tribes_failure]
  rw [← mul_prod_erase _ (q x) (mem_univ i),← mul_prod_erase _ (q y) (mem_univ i),
    ← mul_prod_erase _ (fun k => blockTest i j k (blocks m w x k)) (mem_univ i)]
  rw [he,hb,← sub_mul,mul_pow,hs]
  change (rowFail (blocks m w x i) - rowFail (blocks m w (flip _ x) i))^2 * _ = _
  rw [blocks_flip_same,rowFail_diff]
  simp [blockTest,q]

theorem tribes_probInf_block (i : Fin m) (j : Fin w) (p : ℝ) :
    probInf (tribes m w) (finProdFinEquiv (i,j)) p =
      p^(w-1) * (1-p^w)^(m-1) := by
  unfold probInf
  rw [funext (fun x => tribes_pivotal x i j), probAvg_blocks (blockTest i j),
    ← mul_prod_erase _ _ (mem_univ i)]
  have h0 : blockTest i j i = pivotalRow j := by funext y; simp [blockTest]
  have h1 : (∏ k ∈ univ.erase i, probAvg (blockTest i j k) p) = ∏ _k ∈ univ.erase i, (1-p^w) := by
    apply prod_congr rfl
    intro k hk
    have h : blockTest i j k = rowFail := by funext y; simp [blockTest,(mem_erase.mp hk).1]
    rw [h,rowFail_probability]
  rw [h0,pivotalRow_probability,h1,prod_const,card_erase_of_mem (mem_univ i),card_fin]

theorem tribes_probInf (m w : ℕ) (i : Fin (m*w)) (p : ℝ) :
    probInf (tribes m w) i p = p^(w-1) * (1-p^w)^(m-1) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact tribes_probInf_block a b p

theorem tribes_inf (m w : ℕ) (i : Fin (m*w)) :
    inf (fun x => sign (tribes m w x)) i =
      (1/2)^(w-1) * (1-(1/2:ℝ)^w)^(m-1) := by
  rw [← probInf_half,tribes_probInf]

theorem tribes_mean (m w : ℕ) : avg (event (tribes m w)) = 1 - (1-(1/2:ℝ)^w)^m := by
  rw [← probAvg_half,tribes_probability]

theorem six_bit_tribes :
    avg (event (tribes 3 2)) = 37 / 64 ∧
      ∀ i : Fin 6, inf (fun x => sign (tribes 3 2 x)) i = 18 / 64 := by
  constructor
  · rw [tribes_mean]
    norm_num
  · intro i
    rw [tribes_inf]
    norm_num


/-- Elementary nondegeneracy bound when the number of blocks is a power of two. -/
theorem tribes_empty_range (hw : 1 ≤ w) :
    1/4 ≤ (1-(1/2:ℝ)^w)^(2^w) ∧ (1-(1/2:ℝ)^w)^(2^w) ≤ 1/2 := by
  have hm : 1 ≤ (2:ℝ)^w := one_le_pow₀ (by norm_num)
  have hp : (0:ℝ) < 2^w := by positivity
  let q : ℝ := 1/2^w
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := by unfold q; rw [div_le_iff₀ hp]; simpa using hm
  have hq2 : ((2^w : ℕ) : ℝ) * q = 1 := by
    unfold q
    push_cast
    field_simp
  rw [one_div_pow]
  constructor
  · obtain ⟨a,ha⟩ : ∃ a : ℕ, 2^w = a*2 :=
      ⟨2^(w-1), by rw [← pow_succ,Nat.sub_add_cancel hw]⟩
    have hlow := one_add_mul_le_pow (show -2 ≤ -q by linarith) a
    rw [ha,Nat.cast_mul,Nat.cast_ofNat] at hq2
    have he : 1/2 ≤ (1-q)^a := by
      rw [sub_eq_add_neg]
      linarith only [hlow,hq2]
    rw [ha,pow_mul]
    change 1/4 ≤ ((1-q)^a)^2
    nlinarith only [he]
  · have hs := one_add_mul_le_pow (show -2 ≤ q by linarith) (2^w)
    rw [hq2] at hs
    have hmul : (1+q)*(1-q) ≤ 1 := by nlinarith [sq_nonneg q]
    have hpow := pow_le_one₀ (mul_nonneg (by linarith) (sub_nonneg.mpr hq1)) hmul (n := 2^w)
    rw [mul_pow] at hpow
    have hle := mul_le_mul_of_nonneg_right hs (pow_nonneg (sub_nonneg.mpr hq1) (2^w))
    change (1-q)^(2^w) ≤ 1/2
    linarith only [hpow,hle]

def balancedTribes (w : ℕ) : Signal (2^w*w) := fun x => sign (tribes (2^w) w x)

theorem balanced_signed (w : ℕ) : Signed (balancedTribes w) := by
  intro x
  unfold balancedTribes sign
  split <;> simp

theorem balanced_variance (hw : 1 ≤ w) : 3/4 ≤ variance (balancedTribes w) := by
  have he : balancedTribes w = fun x => 1 - 2 * event (tribes (2^w) w) x := by
    funext x
    cases h : tribes (2^w) w x <;> norm_num [balancedTribes,sign,event,h]
  rw [variance,signed_mass (balanced_signed w),he,avg_sub,avg_const,avg_scale,tribes_mean]
  obtain ⟨hl,hu⟩ := tribes_empty_range hw
  nlinarith only [hl,hu]

theorem log_dimension (hw : 1 ≤ w) :
    (w:ℝ)/2 ≤ Real.log ((2^w*w : ℕ) : ℝ) ∧ Real.log ((2^w*w : ℕ) : ℝ) ≤ 2*w := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0:ℝ) < w := zero_lt_one.trans_le hw'
  push_cast
  rw [Real.log_mul (by positivity) hw0.ne',Real.log_pow]
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num) using 1
    norm_num
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h2 hw0.le,Real.log_nonneg hw']
  · linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show (0:ℝ) < 2 by norm_num)) hw0.le, Real.log_le_self hw0.le]

/-- Every coordinate lies between fixed positive multiples of log(n)/n. -/
theorem balanced_influence (hw : 1 ≤ w) (i : Fin (2^w*w)) :
    let n : ℝ := (2^w*w : ℕ)
    Real.log n / n / 4 ≤ inf (balancedTribes w) i ∧
      inf (balancedTribes w) i ≤ 4 * (Real.log n / n) := by
  let n : ℝ := (2^w*w : ℕ)
  have hn : 0 < n := by unfold n; positivity
  have hp : 0 ≤ 1 - (1/2:ℝ)^w :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hp' : 1 - (1/2:ℝ)^w ≤ 1 := sub_le_self _ (by positivity)
  have hl := (tribes_empty_range hw).1.trans
    (pow_le_pow_of_le_one hp hp' (Nat.sub_le (2^w) 1))
  have hu := pow_le_one₀ hp hp' (n := 2^w-1)
  have he : inf (balancedTribes w) i * n = 2 * w * (1-(1/2:ℝ)^w)^(2^w-1) := by
    unfold balancedTribes n
    rw [tribes_inf,one_div_pow 2 (w-1)]
    push_cast
    have hpow : (2:ℝ)^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hw]
    rw [hpow]
    field_simp
  obtain ⟨ha,hb⟩ := log_dimension hw
  change (w:ℝ)/2 ≤ Real.log n at ha
  change Real.log n ≤ 2*w at hb
  constructor
  · rw [div_le_iff₀ (by norm_num), div_le_iff₀ hn]
    linarith only [he,hb,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) w)]
  · rw [← mul_div_assoc, le_div_iff₀ hn]
    linarith only [he,ha,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) w)]

end BooleanFourierAndSunflowers.Cube
