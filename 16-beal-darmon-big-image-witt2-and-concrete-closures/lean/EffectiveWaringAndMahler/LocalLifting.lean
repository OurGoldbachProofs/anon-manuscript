import Mathlib
import EffectiveWaringAndMahler.DyadicPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.LocalLifting

/-- A unit which changes the next binary digit and leaves lower digits fixed. -/
theorem nextDigit (r j : ℕ) :
    ∃ u : ℕ, (1+2^(j+2))^(2^r) =
      1+(2^(r+2)*2^j)*(1+2*u) := by
  induction r with
  | zero => exact ⟨0, by ring⟩
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+2^r*2^j*(1+2*u)^2,?_⟩
    rw [pow_succ 2 r,pow_mul,hu]
    ring

theorem eitherDigit {a b M : ℕ} (h : a ≡ b [MOD M]) :
    a ≡ b [MOD M*2] ∨ a+M ≡ b [MOD M*2] := by
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp h
  rcases (show ∃ w : ℤ, v = 2*w ∨ v = 2*w+1 from ⟨v/2,by omega⟩) with ⟨w,hw|hw⟩
  · left
    apply Nat.modEq_iff_dvd.mpr
    exact ⟨w,by push_cast;rw [hv,hw];ring⟩
  · right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨w,?_⟩
    push_cast
    rw [hw] at hv
    linarith

theorem digitRoot (r j u : ℕ) :
    ∃ x : ℕ, Odd x ∧ x^(2^r) ≡ 1+2^(r+2)*u [MOD 2^(r+2)*2^j] := by
  induction j with
  | zero =>
    refine ⟨1,by decide,?_⟩
    rw [one_pow,pow_zero,mul_one]
    exact ((Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ u))).symm
  | succ j ih =>
    obtain ⟨x,hx,h⟩ := ih
    rw [pow_succ 2 j, ← mul_assoc]
    rcases eitherDigit h with h0|h1
    · exact ⟨x,hx,h0⟩
    have hu : Odd (1+2^(j+2)) := by
      rw [pow_succ]
      exact ⟨2^(j+1),by ring⟩
    refine ⟨x*(1+2^(j+2)),hx.mul hu,?_⟩
    obtain ⟨w,hw⟩ := nextDigit r j
    rw [mul_pow,hw,mul_add,mul_one,← mul_assoc]
    apply Nat.ModEq.trans _ h1
    apply Nat.ModEq.add_left
    rw [mul_comm (x^(2^r)),mul_assoc]
    have hodd : x^(2^r)*(1+2*w) ≡ 1 [MOD 2] :=
      Nat.odd_iff.mp ((hx.pow).mul (show Odd (1+2*w) from ⟨w,by ring⟩))
    simpa only [mul_one,mul_assoc] using hodd.mul_left' (2^(r+2)*2^j)

theorem unitAtTwo (r a n : ℕ) : ∃ l : List ℕ, l.length ≤ 2^(r+2) ∧
    PowerLists.totalPower (2^r) l ≡ n [MOD 2^a] ∧ ∃ x ∈ l, ¬ 2 ∣ x := by
  let M := 2^(r+2)
  let B := n+M*2^a-1
  have hp : 0 < M := by unfold M; positivity
  have he : B+1 = n+M*2^a := Nat.sub_add_cancel (Nat.add_pos_right _ (by positivity : 0 < M*2^a))
  obtain ⟨x,hx,hu⟩ := digitRoot r a (B/M)
  refine ⟨x :: List.replicate (B%M) 1,?_,?_,x,by simp,?_⟩
  · rw [List.length_cons,List.length_replicate]
    exact Nat.mod_lt _ hp
  · have hc := hu.of_dvd (dvd_mul_left _ M)
    have ht : PowerLists.totalPower (2^r) (List.replicate (B%M) 1) = B%M := by
      simp [PowerLists.totalPower,List.map_replicate,List.sum_replicate]
    rw [PowerLists.sumHead,ht]
    apply (hc.add_right _).trans
    change 1+M*(B/M)+B%M ≡ n [MOD 2^a]
    rw [show 1+M*(B/M)+B%M = n+M*2^a by have := Nat.div_add_mod B M;omega]
    exact (Nat.ModEq.refl n).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ M))
  · rw [Nat.odd_iff] at hx
    omega

end EffectiveWaringAndMahler.LocalLifting

#print axioms EffectiveWaringAndMahler.LocalLifting.nextDigit
#print axioms EffectiveWaringAndMahler.LocalLifting.eitherDigit
#print axioms EffectiveWaringAndMahler.LocalLifting.digitRoot
#print axioms EffectiveWaringAndMahler.LocalLifting.unitAtTwo
