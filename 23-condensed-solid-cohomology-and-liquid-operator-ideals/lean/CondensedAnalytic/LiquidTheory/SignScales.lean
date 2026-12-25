import CondensedAnalytic.LiquidTheory.SignRigidity

/-! Sign blocks of side 2^((d+1)j) with a lower bound against
all rank 2^(dj) approximations, for explicitly large j. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Rigidity
variable {n k e L d j : ℕ}

lemma pow_square (hj : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ 2 j]
    nlinarith [show 0 ≤ (j-3)^2 from Nat.zero_le _]

lemma entropy (hd : 8*(d+1)+12 ≤ j) : 11 + 8*((d+1)*j) < 2^j := by
  apply lt_of_lt_of_le _ (pow_square (by omega : 4 ≤ j))
  have h := Nat.mul_le_mul_right j hd
  nlinarith

lemma card_estimate (hn : 1 ≤ n) :
    (2*(8*n^3)+1)^2 * (n*n+1) ≤ 2^11*n^8 := by
  have h₁ : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
  have h₂ : 1 ≤ n*n := Nat.mul_pos hn hn
  calc
    _ ≤ (32*n^3)^2 * (2*n^2) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by nlinarith)
    _ = _ := by ring

lemma enough (hd : 8*(d+1)+12 ≤ j) (hn : n = 2^((d+1)*j)) (hk : k = 2^(d*j)) :
    (2*(8*n^3)+1)^(2*k*n) * (n*n+1)^(k*n) < 2^(n*n) := by
  have h₀ : 1 ≤ n := hn ▸ Nat.two_pow_pos _
  have hk' : 0 < k := hk ▸ Nat.two_pow_pos _
  have h : n = 2^j*k := by rw [hn,hk,← pow_add]; congr 1; ring
  have he : 2^11*n^8 < 2^(2^j) := by
    rw [hn,← pow_mul,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by rw [mul_comm _ 8]; exact entropy hd)
  calc
    _ = ((2*(8*n^3)+1)^2 * (n*n+1))^(k*n) := by rw [mul_pow,← pow_mul,mul_assoc]
    _ < (2^(2^j))^(k*n) :=
      Nat.pow_lt_pow_left ((card_estimate h₀).trans_lt he) (Nat.mul_pos hk' h₀).ne'
    _ = _ := by rw [← pow_mul,← mul_assoc,← h]

theorem exists_hard (hd : 8*(d+1)+12 ≤ j) :
    ∃ s : Square (2^((d+1)*j)) → Bool, Hard s (2^(d*j)) (2^(d*j)*2^((d+1)*j)) := by
  let n := 2^((d+1)*j)
  let k := 2^(d*j)
  have hn : 1 ≤ n := Nat.two_pow_pos _
  have hk : k ≤ n := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (Nat.le_succ d))
  have he : 4*k*(k*n+1) ≤ 8*n^3 := by
    calc
      _ ≤ 4*n*(2*n^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (by
        nlinarith [Nat.mul_le_mul_right n hk])
      _ = _ := by ring
  exact hard_sign (by positivity) he (enough hd rfl rfl)

def block (d j : ℕ) : Square (2^((d+1)*j)) → Bool :=
  if hd : 8*(d+1)+12 ≤ j then (exists_hard hd).choose else fun _ => false

lemma block_hard (d : ℕ) : ∀ᶠ j in atTop, Hard (block d j) (2^(d*j)) (2^(d*j)*2^((d+1)*j)) := by
  filter_upwards [eventually_ge_atTop (8*(d+1)+12)] with j hj
  rw [block,dite_eq_left hj]
  exact (exists_hard hj).choose_spec

end CondensedAnalytic.LiquidTheory.Rigidity
