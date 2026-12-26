import GraphMatroidUltimateCore.CubeGroupDefs
namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem cubeCarryCocycle (x y z : K) :
    spill x y + spill (x+y) z = spill y z + spill x (y+z) := by
  let c (u v : K) := (u.val + v.val) / p
  have e (u v : K) : (u+v).val + p*c u v = u.val + v.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div _ _
  have h : c x y + c (x+y) z = c y z + c x (y+z) := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos p)
    rw [mul_add,mul_add]
    have a := e x y
    have b := e y z
    have d := e (x+y) z
    have g := e x (y+z)
    rw [add_assoc] at d
    omega
  simpa only [spill,c,Nat.cast_add] using congrArg (fun i : ℕ => (i : K)) h

theorem cubeCarryFour (x a y b : K) :
    spill x a + spill y b + spill (x+a) (y+b) =
    spill x y + spill a b + spill (x+y) (a+b) := by
  rw [add_assoc,← cubeCarryCocycle,← add_assoc,add_assoc x a y,add_comm a y,← add_assoc x y a,
    cubeCarryCocycle x a y,show spill a y = spill y a by simp [spill,add_comm],
    add_comm a y,← cubeCarryCocycle x y a,add_assoc,cubeCarryCocycle (x+y) a b,add_assoc]

theorem cubeFactorAssoc (v : K) (a b c : V K) :
    factor 0 v a b + factor 0 v (a+b) c = factor 0 v b c + factor 0 v a (b+c) := by
  simp [factor]
  linear_combination v * cubeCarryCocycle a.2 b.2 c.2

theorem cubeStepBij (v h l m u : K) (a : V K) : Bijective (cubeStep v h l m u a) :=
  liftBij h a (fun x => h*x.2^2/2+l*x.1+m*x.2+u+v*spill x.2 a.2)

theorem cubeStepZero (v : K) (x : Point K) : cubeStep v 0 0 0 0 0 x = x := by
  have e : spill x.1.2 0 = 0 := by simp [spill,Nat.div_eq_of_lt x.1.2.val_lt]
  simp [cubeStep,loc_zero,e]

theorem cubeProduct (hp : 5 ≤ p) (v h l m u w : K) (a b : V K) (x y : Point K) :
    op (factor 0 v) (cubeStep v h l (m+a.1) u a x)
      (cubeStep v h (l+b.2) (m+b.2*h) w b y) =
    cubeStep v h (l+b.2) (m+b.2*h+a.1) (u+w+a.1*b.2+v*spill a.2 b.2)
      (a+b) (op (factor 0 v) x y) := by
  have hn := twoUnit (p:=p) (by omega)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [cubeStep,op,loc,skew]; ring
  · simp [cubeStep,op,loc,skew]; ring
  · simp [cubeStep,op,factor,loc,skew]
    field_simp
    linear_combination 2*v * cubeCarryFour x.1.2 a.2 y.1.2 b.2

end
end GraphMatroidUltimate
