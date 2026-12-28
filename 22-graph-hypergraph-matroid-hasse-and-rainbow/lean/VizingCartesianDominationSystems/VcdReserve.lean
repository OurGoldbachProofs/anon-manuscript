import VizingCartesianDominationSystems.VcdCreditUpper

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem reserve (hd : Dominates (G.boxProd H) D) (hdim : D.card ≤ gamma G * gamma H)
    (P : Finset W) :
    income H D P + gamma H * (gamma H * price G + 2 * mass D (cloud H P) + mass D P)
      ≤ gamma H * (3 * D.card + P.card * price G) := by
  obtain ⟨Q,hq,hc⟩ := optimal H (missed H P)
  obtain ⟨f,ha⟩ := assign H _ _ hc
  have h := credit_sum hd ha hq
  have i := bill (pair_tariff G) ha D
  rw [← price_eq, Nat.mul_add] at i
  have ip : Q.card * price G ≤ 2 * mass D (missed H P) +
      ∑ x, missingCount (missed H P) Q G D f x := by omega
  have hh : gamma H ≤ P.card + Q.card := by rw [hq]; exact extend_cost H P
  have hg := hdim.trans (Nat.mul_le_mul_right _ (price_ge G))
  linarith only [h,Nat.mul_le_mul_left (gamma H) ip,
    Nat.mul_le_mul_left (P.card + Q.card - gamma H) hg,
    congrArg (· * (price G * gamma H)) (Nat.sub_add_cancel hh),
    congrArg (gamma H * ·) (mass_split D H P)]

end VizingCartesianDominationSystems
