import ErdosHajnalBlockadesAndSixVertexSystems.EhbARamsey
import ErdosHajnalBlockadesAndSixVertexSystems.EhbARamseyPowers
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}

theorem ramsey_at_clique_cap (h : G.CliqueFree (k + 1)) :
    Nat.card V < (k + G.indepNum).choose k :=
  ramsey_binomial G k G.indepNum (Nat.le_of_lt_succ (clique_free_iff_lt.mp h))
    SimpleGraph.cliqueNum_compl.le

theorem ramsey_order_global (h : G.CliqueFree (k + 1)) :
    Nat.card V < (G.indepNum + 1) ^ k :=
  (ramsey_at_clique_cap h).trans_le (choose_offset_bound _ _)

theorem ramsey_order_three (h : G.CliqueFree (k + 1)) (ha : 3 ≤ G.indepNum) :
    Nat.card V ≤ G.indepNum ^ k :=
  Nat.lt_succ_iff.mp ((ramsey_at_clique_cap h).trans_le (choose_offset_sharp ha k))

theorem ramsey_order_large (h : G.CliqueFree (k + 1))
    (hn : (k + 2).choose k ≤ Nat.card V) : Nat.card V ≤ G.indepNum ^ k := by
  apply ramsey_order_three h
  by_contra! ha
  exact ((ramsey_at_clique_cap h).trans_le <|
    (Nat.choose_le_choose k <| Nat.add_le_add_left (show G.indepNum ≤ 2 by omega) k).trans hn).false

/-- The unit-constant independence estimate holds above an explicit threshold. -/
theorem ramsey_large (h : G.CliqueFree (k + 1)) (hk : 0 < k)
    (hn : (k + 2).choose k ≤ Nat.card V) :
    (Nat.card V : ℝ) ^ (1 / (k : ℝ)) ≤ G.indepNum := by
  rw [one_div]
  exact (reciprocal_iff_order hk).mpr (ramsey_order_large h hn)

/-- At all orders a factor of two suffices. -/
theorem ramsey_global (h : G.CliqueFree (k + 1)) (hk : 0 < k) :
    (Nat.card V : ℝ) ^ (1 / (k : ℝ)) ≤ 2 * G.indepNum := by
  rw [one_div]
  have hn : Nat.card V ≤ (2 * G.indepNum) ^ k := by
    rcases isEmpty_or_nonempty V with ht | ht
    · simp
    have hp : 0 < G.indepNum := by
      rw [← SimpleGraph.cliqueNum_compl]
      exact Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite
    exact (ramsey_order_global h).le.trans (Nat.pow_le_pow_left (by omega) k)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (reciprocal_iff_order hk).mpr hn

theorem ramsey_polynomial (k : ℕ) :
    PolynomialEH (SimpleGraph.completeGraph (Fin (k + 1))) (2 * k) := by
  intro V inst G hf
  by_cases hn : Fintype.card V ≤ 1
  · exact small_order_power G hn _
  have hg := homNum_two G (lt_of_not_ge hn)
  have ha : G.indepNum ≤ homNum G := by rw [homNum_eq]; exact le_max_right _ _
  have hsq : G.indepNum + 1 ≤ homNum G ^ 2 := by
    rw [pow_two]
    have h2 := Nat.mul_le_mul_left (homNum G) (show 2 ≤ homNum G from hg)
    omega
  rw [← Nat.card_eq_fintype_card, pow_mul]
  exact (ramsey_order_global (clique_free_iff_induced.mpr hf)).le.trans
    (Nat.pow_le_pow_left hsq k)

theorem ehWith_complete (hk : 0 < k) :
    HasEHWith (SimpleGraph.completeGraph (Fin (k + 1))) ((2 * k : ℕ) : ℝ)⁻¹ :=
  (ehWith_iff_polynomial (by positivity)).mpr (ramsey_polynomial k)

end Ehb
