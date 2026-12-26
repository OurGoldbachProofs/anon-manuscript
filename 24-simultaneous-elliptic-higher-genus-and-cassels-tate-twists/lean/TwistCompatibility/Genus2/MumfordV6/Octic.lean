import TwistCompatibility.Genus2.MumfordV6.Taylor

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem frob (g : (ZMod p)[X]) : g.comp (X^p) = g^p := by
  induction g using Polynomial.induction_on with
  | C a => rw [C_comp,← map_pow,ZMod.pow_card]
  | add f g hf hg => rw [add_comp,hf,hg,add_pow_char]
  | monomial n a _ =>
    rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,ZMod.pow_card,pow_right_comm]

theorem vanishes {f : (ZMod p)[X]} (hf : ∀ x : ZMod p, eval x f = 0) :
    X^p-X ∣ f := by
  have hp := (Fact.out : p.Prime).one_lt
  have hm : (X^p-X : (ZMod p)[X]).Monic :=
    (monic_X_pow p).sub_of_left (degree_lt_degree (by simpa))
  rw [← modByMonic_eq_zero_iff_dvd hm]
  by_contra h
  apply h
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro x
    have he := congrArg (eval x) (modByMonic_add_div f (X^p-X))
    rw [eval_add,eval_mul,eval_sub,eval_pow,eval_X,ZMod.pow_card,sub_self,zero_mul,add_zero,hf] at he
    exact he
  rw [ZMod.card]
  exact (natDegree_lt_natDegree h (degree_modByMonic_lt _ hm)).trans_eq (natDegree_X_pow_sub_X hp)

/-- A separable polynomial of positive degree at most eight cannot take
only nonzero square values on the prime field once p exceeds 28.
The fourth Taylor polynomial for the square root suffices. -/
theorem octic (hp : 28 < p) {g : (ZMod p)[X]} (hs : g.Separable) (h₀ : 0 < g.natDegree)
    (hg : g.natDegree ≤ 8) (hn : ∀ x : ZMod p, eval x g ≠ 0) :
    ∃ x : ZMod p, ¬ IsSquare (eval x g) := by
  by_contra! h
  let z : (ZMod p)[X] := X^p-X
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hz : z.natDegree = p := natDegree_X_pow_sub_X (by omega)
  have hy : z ∣ g^m-1 := by
    apply vanishes
    intro x
    obtain ⟨a,ha⟩ := h x
    have ha' : a ≠ 0 := fun he => hn x (by rw [ha,he,mul_zero])
    rw [eval_sub,eval_pow,eval_one,ha,← pow_two,← pow_mul,show 2*m = p-1 by omega,
      ZMod.pow_card_sub_one_eq_one ha',sub_self]
  obtain ⟨e,he⟩ := taylor_expansion g z hg
  rw [show z+X = X^p by unfold z; ring,frob] at he
  have ht : g*((g^m)^2-1) = g^p-g := by
    rw [mul_sub,← pow_mul,← pow_succ',mul_one,show m*2+1 = p by omega]
  have hdiv := approximation _ _ _ _ _ _ _ _ hy (ht.trans he)
  have hdeg := approx_degree (g := g) (a := derivative g) (b := hasseDeriv 2 g)
    (c := hasseDeriv 3 g) (d := hasseDeriv 4 g) hp hg hz
    (by rw [← hasseDeriv_one']; exact (natDegree_hasseDeriv_le g 1).trans (by omega))
    ((natDegree_hasseDeriv_le g 2).trans (by omega))
    ((natDegree_hasseDeriv_le g 3).trans (by omega))
    ((natDegree_hasseDeriv_le g 4).trans (by omega))
  have hdeg' : (128*g^4*g^m).natDegree < 5*p := by
    have hmul := Nat.mul_le_mul_left m hg
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow]
    have hc : (128*g^4).natDegree ≤ 32 := by compute_degree!; omega
    omega
  have hzero := eq_zero_of_dvd_of_natDegree_lt hdiv (by
    rw [natDegree_pow,hz]
    exact (natDegree_sub_le _ _).trans_lt (max_lt hdeg' hdeg))
  have hcop : IsCoprime g z := by
    obtain ⟨b,hb⟩ := hy
    obtain ⟨c,hc⟩ := dvd_pow_self g (show m ≠ 0 by omega)
    refine ⟨c,-b,?_⟩
    rw [hc] at hb
    linear_combination hb
  have hf := obstruction _ _ _ _ _ _ _ (sub_eq_zero.mp hzero) hcop hs
  have h5 := eq_zero_of_dvd_of_natDegree_lt hf (by rw [natDegree_ofNat]; exact h₀)
  have he' : (5 : ZMod p) = 0 := by simpa using congrArg (eval 0) h5
  have hm' := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using he')
  exact not_le_of_gt (show 5 < p by omega) (Nat.le_of_dvd (by decide) hm')

end TwistCompatibility.Genus2.MumfordV6.Residue
