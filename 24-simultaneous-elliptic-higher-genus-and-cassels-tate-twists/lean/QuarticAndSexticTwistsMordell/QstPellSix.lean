module
public import QuarticAndSexticTwistsMordell.QstNormSix
public import QuarticAndSexticTwistsMordell.QstThueTwentyFour
public import QuarticAndSexticTwistsMordell.QstIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma pellShort {q t : ℤ} (h : q^2 - 6*t^2 = 1) (hs : |t| ≤ 6) :
    t = 0 ∨ ((t = 2 ∨ t = -2) ∧ (q = 5 ∨ q = -5)) := by
  have hp : -15 ≤ q ∧ q ≤ 15 := by
    rw [abs_le] at hs
    constructor <;> nlinarith
  have test : ∀ a : Fin 31, ∀ b : Fin 13, let x : ℤ := a.val-15; let y : ℤ := b.val-6
    x^2-6*y^2=1 → y = 0 ∨ ((y = 2 ∨ y = -2) ∧ (x = 5 ∨ x = -5)) := by decide +kernel
  rw [abs_le] at hs
  have he := test ⟨(q+15).toNat,by omega⟩ ⟨(t+6).toNat,by omega⟩
  dsimp only at he
  rw [show ((q+15).toNat:ℤ)-15 = q by omega,show ((t+6).toNat:ℤ)-6 = t by omega] at he
  exact he h

lemma pellShorter {q t : ℤ} (h : q^2 - 6*t^2 = 1) (hs : 6 < |t|) :
    (485*t - 198*q).natAbs < t.natAbs ∨ (485*t + 198*q).natAbs < t.natAbs := by
  have hl : 484*|t| < 198*|q| := by
    nlinarith [sq_abs t, sq_abs q, abs_nonneg q, abs_nonneg t]
  have hu : 198*|q| < 486*|t| := by
    nlinarith [sq_abs t, sq_abs q, abs_nonneg q, show 7 ≤ |t| by omega]
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hl hu
  omega

/-- Reduce the unit by the cube of 5 + 2√6, preserving the prescribed coefficient. -/
lemma pellReduce (q t a b : ℤ) (h : q^2-6*t^2=1)
    (he : q * imagCube a b + t * realCube a b = 2) :
    ∃ A B : ℤ, form24 A B = 2 ∧ a^2-6*b^2 = A^2-6*B^2 := by
  induction t using (measure Int.natAbs).wf.induction generalizing q a b with
  | h t ih =>
    by_cases small : |t| ≤ 6
    · rcases pellShort h small with rfl | ⟨ht,hq⟩
      · have hd : (3:ℤ) ∣ 2 :=
          ⟨q*(a^2*b+2*b^3), by unfold imagCube at he; linear_combination -he⟩
        contradiction
      unfold imagCube realCube at he
      rcases ht with rfl|rfl <;> rcases hq with rfl|rfl
      · exact ⟨a,b,by unfold form24; linear_combination he,rfl⟩
      · exact ⟨a,-b,by unfold form24; linear_combination he,by ring⟩
      · exact ⟨-a,b,by unfold form24; linear_combination he,by ring⟩
      · exact ⟨-a,-b,by unfold form24; linear_combination he,by ring⟩
    rcases pellShorter h (lt_of_not_ge small) with hlt|hlt
    · obtain ⟨A,B,hf,hn⟩ := ih _ hlt (485*q - 1188*t) (5*a + 12*b) (2*a + 5*b)
        (by linear_combination h) (by unfold imagCube realCube at *; linear_combination he)
      exact ⟨A,B,hf,by linear_combination hn⟩
    · obtain ⟨A,B,hf,hn⟩ := ih _ hlt (485*q + 1188*t) (5*a - 12*b) (-2*a + 5*b)
        (by linear_combination h) (by unfold imagCube realCube at *; linear_combination he)
      exact ⟨A,B,hf,by linear_combination hn⟩

lemma sixNoNegative (q t : ℤ) (h : q^2-6*t^2 = -1) : False := by
  have he := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at he
  exact (by decide : ∀ a b : ZMod 3, a^2 - 6*b^2 ≠ -1) q t he

theorem norm24_complete : NormDescent24 := by
  intro x y h
  have hx : x ≠ 0 := by
    intro hh
    rw [hh] at h
    rcases le_or_gt y 0 with hy|hy
    · rcases le_or_gt y (-5) with ha|ha <;> nlinarith
    · rcases le_or_gt y 4 with ha|ha <;> nlinarith
  obtain ⟨a,b,hn,⟨t,ht⟩,q,hq⟩ := sixDivisible hx h
  let u := realCube a b
  let v := imagCube a b
  change 2*u-y*v=x^3*t at ht
  change y*u-12*v=x^3*q at hq
  have hn' : x^3*(q^2-6*t^2) = u^2-6*v^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    linear_combination -(y*u-12*v+x^3*q)*hq + 6*(2*u-y*v+x^3*t)*ht + (u^2-6*v^2)*h
  have hnx : a^2-6*b^2 = x := by
    rcases hn with h'|h'
    · exact h'
    have hs : u^2-6*v^2 = -(x^3) := by
      unfold u v realCube imagCube
      rw [show x = -(a^2-6*b^2) by linarith]
      ring
    exact (sixNoNegative q t (mul_left_cancel₀ (pow_ne_zero 3 hx) (by rw [hn',hs];ring))).elim
  have hs : u^2-6*v^2 = x^3 := by
    unfold u v realCube imagCube
    rw [← hnx]
    ring
  have hqt : q^2-6*t^2 = 1 := mul_left_cancel₀ (pow_ne_zero 3 hx) (by rw [hn',hs,mul_one])
  have hcoef : q*v+t*u=2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    linear_combination -v*hq - u*ht + 2*hs
  obtain ⟨A,B,hf,ha⟩ := pellReduce q t a b hqt hcoef
  exact ⟨A,B,hf,hnx.symm.trans ha⟩

theorem hallTwentyFour (x y : ℤ) : y^2 = x^3 + 24 ↔ (x,y) ∈ censusTwentyFour :=
  all24 norm24_complete thue24_complete x y

end QuarticAndSexticTwistsMordell
