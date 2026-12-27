module
public import QuarticAndSexticTwistsMordell.QstPrimary
public import QuarticAndSexticTwistsMordell.QstParity
public import QuarticAndSexticTwistsMordell.QstQuarticKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def oddPartSign (a : ℕ) : ℤ :=
  ∏ p ∈ a.primeFactors, quarticOdd p 1

lemma squarefree_sign {a : ℕ} (ha : Squarefree a) (ho : ¬ 2 ∣ a) :
    quarticSign a = -quarticTwo 0 a * oddPartSign a := by
  simp only [quarticSign, locUnit, Int.natAbs_natCast, Nat.factorization_eq_zero_of_not_dvd ho,
    pow_zero, Int.ediv_one, oddPartSign]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have h : p ≠ 2 := fun he => ho (he ▸ hd)
  rw [ite_eq_right h, Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp) hd]

lemma grow_prime {a p : ℕ} (ha : Squarefree a) (hp : p.Prime) (hd : ¬ p ∣ a) :
    Squarefree (a*p) ∧ (a*p).primeFactors.card = a.primeFactors.card + 1 ∧
    oddPartSign (a*p) = quarticOdd p 1 * oddPartSign a := by
  have h := (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hd).symm).mpr
    ⟨ha, hp.prime.squarefree⟩
  have he : p ∉ a.primeFactors := fun hh => hd (Nat.dvd_of_mem_primeFactors hh)
  refine ⟨h, ?_⟩
  simp only [oddPartSign, Nat.primeFactors_mul ha.ne_zero hp.ne_zero, hp.primeFactors,
    Finset.union_singleton, Finset.card_insert_of_notMem he, Finset.prod_insert he, and_self]

lemma squarefree_twist {a p : ℕ} (ha : Squarefree a) (hp : p.Prime) (hd : ¬p ∣ a) :
    PowerFree 4 (↑(a*p)) ∧ ¬ IsSquare (↑(a*p) : ℤ) := by
  have h := (grow_prime ha hp hd).1
  have hf (q : ℕ) (hq : q.Prime) := Nat.squarefree_iff_prime_squarefree.mp h q hq
  constructor
  · refine ⟨by exact_mod_cast h.ne_zero, fun q hq hdq => hf q hq ?_⟩
    rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_natCast] at hdq
    exact (show q*q ∣ q^4 by rw [← pow_two]; exact Nat.pow_dvd_pow _ (by decide)).trans hdq
  · rintro ⟨b,hb⟩
    have hx := congrArg Int.natAbs hb
    rw [Int.natAbs_natCast, Int.natAbs_mul] at hx
    have hh : p ∣ b.natAbs * b.natAbs := hx ▸ dvd_mul_left p a
    have hh' := (hp.dvd_mul.mp hh).elim id id
    exact hf p hp (hx.symm ▸ mul_dvd_mul hh' hh')

lemma window_prime {L U : ℕ} {test : ℕ → Prop} [DecidablePred test]
    (W : ArtinWindow L U test) : ∃ p, L < p ∧ p ≤ U ∧ test p := by
  have hn : 0 < ((Finset.Ioc L U).filter test).card := by
    have h := (abs_le.mp W.bound).1
    have h' := W.margin
    exact_mod_cast (show (0 : ℝ) < (((Finset.Ioc L U).filter test).card : ℝ) by linarith)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hn
  obtain ⟨h,ht⟩ := Finset.mem_filter.mp hp
  exact ⟨p, (Finset.mem_Ioc.mp h).1, (Finset.mem_Ioc.mp h).2, ht⟩

lemma sign_from_residue {a p z : ℕ} (ha : Squarefree a) (ho : ¬ 2 ∣ a)
    (hp : p.Prime) (hp2 : ¬ 2 ∣ p) (hd : ¬p ∣ a) (h : p ≡ z [MOD 16]) :
    quarticSign (↑(a*p)) =
      -quarticTwo 0 (↑(a*z)) * (quarticOdd z 1 * oddPartSign a) := by
  have hg := grow_prime ha hp hd
  rw [squarefree_sign hg.1 (fun he => (Nat.prime_two.dvd_mul.mp he).elim ho hp2), hg.2.2]
  have hi : ((↑(a*p) : ℤ) % 16) = ↑(a*z) % 16 := by
    exact_mod_cast (show (a*p) % 16 = (a*z) % 16 from h.mul_left a)
  have hj : p % 8 = z % 8 := Nat.ModEq.of_dvd (by decide : 8 ∣ 16) h
  simp only [quarticTwo, quarticOdd, hi, hj]

/-- One prime extension of an arbitrary squarefree prefix. The splitting test
is supplied before the interval estimate, and is compared pointwise. -/
theorem finite_window {L U a z M k b t : ℕ} (test : ℕ → Prop) [DecidablePred test]
    (A : Squarefree a) (oddA : ¬2 ∣ a) (size : a.primeFactors.card + 1 = k)
    (bit : b ≤ 1)
    (sign : -quarticTwo 0 (↑(a*z)) * (quarticOdd z 1 * oddPartSign a) = (-1)^b)
    (W : ArtinWindow L U test)
    (frob : ∀ p, test p → p.Prime ∧ ¬2 ∣ p ∧ ¬p ∣ a ∧ p ≡ z [MOD 16] ∧ p ≡ z [MOD M])
    (rank sel : ℕ → ℕ) (Sha : ℕ → Type) [∀ d, AddCommGroup (Sha d)]
    (B : ∀ d : ℕ, PowerFree 4 d → StrongBSD (qCurve d).Point (quarticSign d) (rank d))
    (bound : ∀ p, test p → sel (a*p) ≤ 2*t + b + 1)
    (C : ∀ p, test p → Comparison 2 (rank (a*p)) 1 (sel (a*p)) t (Sha (a*p))) :
    ∃ p, L < p ∧ p ≤ U ∧ p.Prime ∧ PowerFree 4 (↑(a*p)) ∧ ¬IsSquare (↑(a*p) : ℤ) ∧
      (a*p).primeFactors.card = k ∧ Nat.card (killed 2 (qCurve (↑(a*p) : ℤ)).Point) = 2 ∧
      (a*p) % M = (a*z) % M ∧
      quarticSign (↑(a*p)) = (-1)^b ∧ rank (a*p) = b ∧
      Nonempty (Sha (a*p) ≃+ (Fin (2*t) → ZMod 2)) := by
  obtain ⟨p, hl, hu, ht⟩ := window_prime W
  obtain ⟨hp,ho,hd,h16,hm⟩ := frob p ht
  obtain ⟨hf,ns⟩ := squarefree_twist A hp hd
  have hs := (sign_from_residue A oddA hp ho hd h16).trans sign
  refine ⟨p,hl,hu,hp,hf,ns,(grow_prime A hp hd).2.1.trans size,
    qTwoCard (qParamNe (qPrimeCriterion.mpr hf)) ns,hm.mul_left a,
    hs,lift_two (C p ht) ?_ (bound p ht)⟩
  by_cases hb : b = 0
  · omega
  · have he : b = 1 := by omega
    rw [he,pow_one] at hs
    exact he.symm ▸ (negative_sign (B _ hf) hs).1

end QuarticAndSexticTwistsMordell
