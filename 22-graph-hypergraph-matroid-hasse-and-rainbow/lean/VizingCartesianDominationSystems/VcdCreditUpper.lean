import VizingCartesianDominationSystems.VcdBonus
import VizingCartesianDominationSystems.VcdBilling
import VizingCartesianDominationSystems.VcdTariffCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

noncomputable def income (H : SimpleGraph W) (D : Finset (V × W)) (P : Finset W) :=
  ∑ x, min (loadAt D x) (gamma H) * credit H D P x

theorem credit_sum {P Q : Finset W} {f : W → W}
    (hd : Dominates (G.boxProd H) D) (ha : Assignment H (missed H P) Q f)
    (hq : Q.card = cost H (missed H P)) :
    income H D P + gamma H * (∑ x, missingCount (missed H P) Q G D f x)
      + gamma H * mass D P ≤ (P.card + Q.card - gamma H) * D.card + gamma H * D.card := by
  let m := missingCount (missed H P) Q G D f
  let r := P.card + Q.card - gamma H
  have he : gamma H + r = P.card + Q.card :=
    Nat.add_sub_of_le (hq.symm ▸ extend_cost H P)
  have h (x : V) : min (loadAt D x) (gamma H) * credit H D P x + gamma H * m x ≤
      r * loadAt D x + gamma H * (outside (row D x) P).card := by
    let u := min (loadAt D x) (gamma H)
    let w := (outside (row D x) P).card
    have h1 : credit H D P x + m x ≤ r + w := by
      have := replace_global hd ha x
      unfold m w
      omega
    have h2 : m x ≤ w := replace_local hd ha hq x
    have h3 : u ≤ gamma H := min_le_right _ _
    have h4 : u ≤ loadAt D x := min_le_left _ _
    change u * _ + _ ≤ _ + gamma H * w
    linarith only [Nat.mul_le_mul_left u h1, Nat.mul_le_mul_left r h4,
      Nat.mul_le_mul_left (gamma H - u) h2,
      congrArg (· * m x) (Nat.sub_add_cancel h3), congrArg (· * w) (Nat.sub_add_cancel h3)]
  have i := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, total_load] at i
  have j := congrArg (gamma H * ·) (outside_total D P)
  rw [Nat.mul_add] at j
  unfold income
  unfold r m at i
  omega

end VizingCartesianDominationSystems
