import PoissonMaster.MultiPacket.ReflectionBridge
import PoissonMaster.MultiJump.WallSigns
import PoissonMaster.MultiJump.WallMixed
import PoissonMaster.MultiJump.WallEven
import PoissonMaster.MultiJump.WallDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace PoissonMaster.MultiJump
open Finset

/-- Pass the strict price slack and threshold out of the actual grid check. -/
theorem grid_wall {L low τ d k lam y h : ℚ} {dual : Bool} {p b c : List Grid.Cell}
    (cert : Grid.check L low τ d k dual lam y h p b c = true)
    (x G F P : ℝ) (hx : 0 ≤ x) (hg : 0 < G) (model : F ≤ (L:ℝ)*G)
    (err : P-F ≤ (2/10^9)*G) (win : G < (2*x/(1+2*x))*P) : (y:ℝ) < x := by
  unfold Grid.check at cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨_,_,_,_,_,_,hl,he,hy,_⟩ := cert.1.1.1.1.1.1
  have hl' : (1:ℝ) < lam := by exact_mod_cast (show (1:ℚ) < lam by linarith)
  have he' : ((L+2/10^9:ℚ):ℝ) < (lam:ℝ) := by exact_mod_cast he
  push_cast at he'
  have hp : P ≤ (lam:ℝ)*G := by
    linarith only [err,model,mul_lt_mul_of_pos_right he' hg]
  rw [hy]
  push_cast
  exact Reflection.necessity _ x G P hl' hx hg hp win

theorem mixed_wall (x G F P : ℝ) (hx : 0 ≤ x) (hg : 0 < G)
    (model : F ≤ 220191999/100000000*G)
    (err : P-F ≤ (2/10^9)*G) (win : G < (2*x/(1+2*x))*P) : 3125/7512 < x := by
  have w := grid_wall Grid.mixed x G F P hx hg (by push_cast; exact model) err win
  push_cast at w
  exact w

theorem single_wall (x G F P : ℝ) (hx : 0 ≤ x) (hg : 0 < G)
    (model : F ≤ 135779499/100000000*G)
    (err : P-F ≤ (2/10^9)*G) (win : G < (2*x/(1+2*x))*P) :
    100000/71559 < x ∧ 5000/3583 < x := by
  have w := grid_wall Grid.even x G F P hx hg (by push_cast; exact model) err win
  push_cast at w
  exact ⟨w, lt_trans (by norm_num) w⟩

/-- The two nonnegative penalties pay the unsigned cross term. -/
theorem coupled_wall (x G J F R P X Y cross a b : ℝ)
    (hx : 0 ≤ x) (hg : 0 < G+J) (ha : 0 < a) (hab : 1 ≤ 4*a*b)
    (wide : F + a*X^2 ≤ 138030999/100000000*G)
    (narrow : R + b*Y^2 ≤ 138030999/100000000*J)
    (hc : cross ≤ X*Y) (err : P-(F+R+cross) ≤ (2/10^9)*(G+J))
    (win : G+J < (2*x/(1+2*x))*P) : 50000/38031 < x ∧ 500/381 < x := by
  have t := MultiPacket.Reflection.payCross a b 1 X Y ha (by simpa using hab)
  have w := grid_wall Grid.dual x (G+J) (F+R+cross) P hx hg
    (by push_cast; linarith only [t,wide,narrow,hc]) err win
  push_cast at w
  exact ⟨w, lt_trans (by norm_num) w⟩

/-- A priced finite reflected family supplies the model inequality.
Any unused reserve is nonnegative since every parent cost is at most one. -/
theorem priced {ι κ π : Type*} [Fintype ι] [Fintype κ] [Fintype π]
    {T : Test ι} {B : PoissonMaster.Reflection.Bins ι κ}
    {L low τ d k lam y h : ℚ} {dual : Bool} {p b c : List Grid.Cell}
    (cert : Grid.check L low τ d k dual lam y h p b c = true)
    {δ a e : ℝ} (A : MultiPacket.Priced T B π L k δ τ a e)
    (hd : 0 < δ) (ht : 0 ≤ (τ:ℝ)) (he : e^2 ≤ 4*δ*((L:ℝ)-τ-a))
    (x P : ℝ) (hx : 0 ≤ x) (hg : 0 < T.G)
    (err : P-T.benefit ≤ (2/10^9)*T.G)
    (win : T.G < (2*x/(1+2*x))*P) : (y:ℝ) < x := by
  apply grid_wall cert x T.G T.benefit P hx hg _ err win
  apply (MultiPacket.priced_bound A hd he).trans
  exact sub_le_self _ (mul_nonneg ht
    (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (A.range i)) (sq_nonneg _)))

end PoissonMaster.MultiJump
