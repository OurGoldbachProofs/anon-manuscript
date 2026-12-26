import CondensedDeepExt.C3Witness

/-! Optimisation on a rectangular source and target with independent keys.
The short-side threshold is capped at the source dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace CondensedFrontier.Rectangular
open CondensedDeepExt.C3Mobius

def level (n b : ℕ) := min n ((11*b+17)/18)

def tariff (n b l y m a : ℝ) : ℝ :=
  l*(n-l)+y*(b-y)+l*y-a*(l-m)*(y-m)

def gap (n b l y m k : ℝ) : ℝ :=
  18*tariff n b l y m (7/18) - 11*n*b - 18*(m*k-m*(m+1)/2)

lemma bend {c d u x v : ℝ} (hx : u ≤ x) (hv : x ≤ v)
    (hu : 0 ≤ d+u*(c-18*u)) (hw : 0 ≤ d+v*(c-18*v)) :
    0 ≤ d+x*(c-18*x) := by
  rcases le_total (18*(x+u)) c with h|h
  · linarith only [hu,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  · have hb : c ≤ 18*(x+v) := by linarith only [h,hx,hv]
    linarith only [hw,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hb)]

lemma along_source {n b l y m k : ℝ} (hl : k ≤ l) (hn : l ≤ n)
    (ha : 0 ≤ gap n b k y m k) (hc : 0 ≤ gap n b n y m k) :
    0 ≤ gap n b l y m k := by
  have he (x) : gap n b x y m k = gap n b 0 y m k + x*(18*n+11*y+7*m-18*x) := by
    unfold gap tariff
    ring
  rw [he] at ha hc ⊢
  exact bend hl hn ha hc

lemma along_target {n b l y m k : ℝ} (hy : k ≤ y) (hb : y ≤ b)
    (ha : 0 ≤ gap n b l k m k) (hc : 0 ≤ gap n b l b m k) :
    0 ≤ gap n b l y m k := by
  have he (x) : gap n b l x m k = gap n b l 0 m k + x*(18*b+11*l+7*m-18*x) := by
    unfold gap tariff
    ring
  rw [he] at ha hc ⊢
  exact bend hy hb ha hc

lemma low_corner {n b m k : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hb : k ≤ b)
    (hd : 0 ≤ (n-k)*(18*k-11*b)) (hr : 11*k ≤ 7*b+9)
    (hi : k ≤ 2 ∨ 3 ≤ k) : 0 ≤ gap n b k k m k := by
  have he : gap n b k k m k =
      (n-k)*(18*k-11*b) + k*(7*b-9*k) + 2*(k-m)^2 + 9*m := by
    unfold gap tariff
    ring
  rw [he]
  rcases hi with hl|hl
  · linarith only [hd,mul_nonneg hk (sub_nonneg.mpr hb),sq_nonneg m,
      mul_nonneg hm (show 0 ≤ 9-4*k by linarith only [hl])]
  · linarith only [hd,mul_nonneg hk (show 0 ≤ 7*b+9-11*k by linarith only [hr]),
      sq_nonneg (4*(k-m)-9),sq_nonneg (k-3),hl]

lemma rectangle {n b l y m k : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hkn : k ≤ n) (hnb : n ≤ b) (hl : k ≤ l) (hn : l ≤ n) (hy : k ≤ y) (hb : y ≤ b)
    (hd : k=n ∨ 11*b ≤ 18*k) (hr : 11*k ≤ 7*b+9) (hi : k ≤ 2 ∨ 3 ≤ k) :
    0 ≤ gap n b l y m k := by
  have hd' : 0 ≤ (n-k)*(18*k-11*b) := by
    rcases hd with h|h
    · rw [h,sub_self,zero_mul]
    · exact mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr h)
  have ha := low_corner hk hm (hkn.trans hnb) hd' hr hi
  have hu (s : ℝ) (hs : k ≤ s) : 0 ≤ gap s b s b m k := by
    unfold gap tariff
    linarith only [sq_nonneg m,
      mul_nonneg hm (show 0 ≤ 7*s+7*b+9-18*k by linarith only [hr,hs])]
  have hc : 0 ≤ gap n b k b m k := by
    unfold gap tariff
    linarith only [sq_nonneg m,hd',
      mul_nonneg hm (show 0 ≤ 7*b+9-11*k by linarith only [hr])]
  have he : 0 ≤ gap n b n k m k := by
    rcases hd with h|h
    · rw [← h] at ha ⊢
      exact ha
    rcases le_total (11*k+7*m) (11*b) with hz|hz
    · have hbk : 0 ≤ gap b b k b m k := by
        unfold gap tariff
        linarith only [sq_nonneg m,mul_nonneg (sub_nonneg.mpr (hkn.trans hnb)) (sub_nonneg.mpr h),
          mul_nonneg hm (show 0 ≤ 7*b+9-11*k by linarith only [hr])]
      unfold gap tariff at hbk ⊢
      linarith only [hbk,mul_nonneg (sub_nonneg.mpr hnb) (sub_nonneg.mpr hz)]
    · have hkk := low_corner (n := k) hk hm (hkn.trans hnb)
        (by rw [sub_self,zero_mul]) hr hi
      unfold gap tariff at hkk ⊢
      linarith only [hkk,mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr hz)]
  exact along_source hl hn (along_target hy hb ha hc) (along_target hy hb he (hu n hkn))

variable {n b l y m k : ℕ}

lemma exponent_real (hm : m ≤ k) :
    (exponent k m : ℝ) = (m:ℝ)*k-(m:ℝ)*(m+1)/2 := by
  induction m generalizing k with
  | zero => simp [exponent]
  | succ m ih =>
    obtain _|k := k
    · omega
    rw [exp_upper (show m ≤ k by omega),Nat.cast_add,ih (by omega)]
    push_cast
    ring

lemma level_le (n b : ℕ) : level n b ≤ n := min_le_left _ _

theorem degree {a : ℝ} (ha : 7/18 ≤ a)
    (hnb : n ≤ b) (hl : level n b ≤ l) (hn : l ≤ n)
    (hy : level n b ≤ y) (hb : y ≤ b) (hm : m ≤ level n b) :
    (1-a)*n*b + exponent (level n b) m ≤ tariff n b l y m a := by
  let i := level n b
  have hik : i ≤ n := level_le _ _
  have hd : (i:ℝ) = n ∨ 11*(b:ℝ) ≤ 18*i := by
    have h : i = n ∨ 11*b ≤ 18*i := by unfold i level; omega
    exact_mod_cast h
  have hr : 11*(i:ℝ) ≤ 7*b+9 := by
    have h : 11*i ≤ 7*b+9 := by unfold i level; omega
    exact_mod_cast h
  have hi : (i:ℝ) ≤ 2 ∨ 3 ≤ (i:ℝ) := by
    exact_mod_cast (show i ≤ 2 ∨ 3 ≤ i by omega)
  have ht := rectangle (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) m)
    (by exact_mod_cast hik) (by exact_mod_cast hnb) (l := l)
    (by exact_mod_cast hl) (by exact_mod_cast hn) (y := y)
    (by exact_mod_cast hy) (by exact_mod_cast hb) hd hr hi
  have hm' : (l:ℝ)-m ≤ n := by
    exact (sub_le_self _ (Nat.cast_nonneg m)).trans (by exact_mod_cast hn)
  have hy' : (y:ℝ)-m ≤ b := by
    exact (sub_le_self _ (Nat.cast_nonneg m)).trans (by exact_mod_cast hb)
  have he := mul_le_mul hm' hy' (sub_nonneg.mpr (by exact_mod_cast hm.trans hy)) (Nat.cast_nonneg _)
  rw [exponent_real hm]
  change (1-a)*n*b + ((m:ℝ)*i-(m:ℝ)*(m+1)/2) ≤ _
  unfold gap tariff at ht
  unfold tariff
  linarith only [ht,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he)]

end CondensedFrontier.Rectangular
