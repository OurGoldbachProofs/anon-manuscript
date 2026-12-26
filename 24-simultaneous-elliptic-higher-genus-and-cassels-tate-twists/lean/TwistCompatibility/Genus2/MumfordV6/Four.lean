import TwistCompatibility.Genus2.MumfordV6.Small

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Polynomial Elliptic.Odd

variable {p : ℕ} [Fact p.Prime] {a b c d : ZMod p}

def factor (a : ZMod p) : (ZMod p)[X] := X^2-C a

theorem factor_monic (a : ZMod p) : (factor a).Monic :=
  (monic_X_pow 2).sub_of_left (degree_lt_degree (by simp))

theorem factor_degree (a : ZMod p) : (factor a).natDegree = 2 :=
  (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)

theorem factor_separable (hp : p ≠ 2) (ha : ¬ IsSquare a) : (factor a).Separable :=
  separable_X_pow_sub_C' p 2 a (fun h => hp
    ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h)) (nz_of_ns ha)

theorem factor_coprime (h : a ≠ b) : IsCoprime (factor a) (factor b) := by
  refine ⟨C (b-a)⁻¹,-C (b-a)⁻¹,?_⟩
  rw [neg_mul,← sub_eq_add_neg,← mul_sub,factor,factor,sub_sub_sub_cancel_left,
    ← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),map_one]

theorem factor_eval (x a : ZMod p) : eval x (factor a) = x^2-a := by simp [factor]

theorem factor_ne (ha : ¬ IsSquare a) (x : ZMod p) : eval x (factor a) ≠ 0 := by
  rw [factor_eval,Ne,sub_eq_zero]
  exact fun h => ha (h ▸ IsSquare.sq _)

/-- For any four distinct nonsquares there is a square argument where
their four root differences have nonsquare product. -/
theorem four (hp : p ≠ 2) (ha : ¬IsSquare a) (hb : ¬IsSquare b)
    (hc : ¬IsSquare c) (hd : ¬IsSquare d)
    (hne : ¬(a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d)) :
    ∃ x : ZMod p, ¬IsSquare ((x^2-a)*(x^2-b)*(x^2-c)*(x^2-d)) := by
  by_cases h : p ≤ 28
  · exact small_octic hp h ha hb hc hd hne
  push Not at hne
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hne
  let g := factor a * factor b * factor c * factor d
  have hs : g.Separable :=
    (((factor_separable hp ha).mul (factor_separable hp hb) (factor_coprime hab)).mul
      (factor_separable hp hc) ((factor_coprime hac).mul_left (factor_coprime hbc))).mul
        (factor_separable hp hd)
        (((factor_coprime had).mul_left (factor_coprime hbd)).mul_left (factor_coprime hcd))
  have hg : g.natDegree = 8 := by
    unfold g
    rw [(((factor_monic _).mul (factor_monic _)).mul (factor_monic _)).natDegree_mul
      (factor_monic _), ((factor_monic _).mul (factor_monic _)).natDegree_mul (factor_monic _),
      (factor_monic _).natDegree_mul (factor_monic _)]
    simp [factor_degree]
  have hn (x : ZMod p) : eval x g ≠ 0 := by
    simp only [g,eval_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (factor_ne ha _) (factor_ne hb _))
      (factor_ne hc _)) (factor_ne hd _)
  simpa only [g,eval_mul,factor_eval] using octic (lt_of_not_ge h) hs (by omega) hg.le hn

end TwistCompatibility.Genus2.MumfordV6.Residue
