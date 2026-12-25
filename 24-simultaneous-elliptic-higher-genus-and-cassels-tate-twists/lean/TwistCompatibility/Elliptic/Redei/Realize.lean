import TwistCompatibility.Elliptic.Redei.Matrix

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]


theorem residue_choice (p : ℕ) (hp : Nat.Prime p) (ho : p ≠ 2) (l : Label) (z : Bit) :
    ∃ a : ℕ, a.Coprime p ∧ ∀ q : ℕ, q ≡ a [MOD p] → symbol (signed l q) p = z := by
  let : Fact p.Prime := ⟨hp⟩
  have h : ∃ x : ZMod p, x ≠ 0 ∧ (if ¬ IsSquare x then (1 : Bit) else 0) = z := by
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) z with h|h
    · exact ⟨1,one_ne_zero,by simp [h]⟩
    · obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
        (by rw [ZMod.ringChar_zmod_n]; exact ho)
      exact ⟨x,fun e => hx (by rw [e]; simp), by simp [h,hx]⟩
  obtain ⟨x,hx,he⟩ := h
  let y := if l.val < 4 then x else -x
  refine ⟨y.val,?_,?_⟩
  · rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,
      ZMod.natCast_zmod_val]
    unfold y
    split <;> simp [hx]
  intro q hq
  have hy := (ZMod.natCast_eq_natCast_iff q y.val p).mpr hq
  rw [ZMod.natCast_zmod_val] at hy
  have ha : ((signed l q : ℤ) : ZMod p) = x := by
    unfold signed
    split <;> rename_i h <;> simp [hy,y,h]
  simpa only [symbol,ZMod.nonsquare_iff_jacobiSym_eq_neg_one,ha] using he

theorem coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m := by
  unfold Nat.Coprime at *
  rw [Nat.gcd_comm,Nat.gcd_rec m a, show a % m = b % m from h,← Nat.gcd_rec,Nat.gcd_comm]
  exact hb

/-- Every sign, dyadic class and system of signed residue bits occurs
at arbitrarily large primes outside the support. -/
theorem realize (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (l : Label) (z : ℕ → Bit) (N : ℕ) :
    ∃ q > N, Nat.Prime q ∧ q ≠ 2 ∧ q ∉ P ∧ q % 8 = qResidue l ∧
      ∀ p ∈ P, symbol (signed l q) p = z p := by
  choose! a ha using fun i (hi : i ∈ P) =>
    residue_choice i (hp i hi).1 (hp i hi).2 l (z i)
  let L := ∏ i ∈ P, i
  obtain ⟨w,hw⟩ := Nat.chineseRemainderOfFinset a (fun i => i) P
    (fun i hi => (hp i hi).1.ne_zero)
    (fun i hi j hj h => (Nat.coprime_primes (hp i hi).1 (hp j hj).1).mpr h)
  have hL : Nat.Coprime 8 L := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact (Nat.coprime_two_left.mpr ((hp i hi).1.odd_of_ne_two (hp i hi).2)).pow_left 3
  obtain ⟨u,h₈,hu⟩ := Nat.chineseRemainder hL (qResidue l) w
  have hlu := (show ∀ t : Label, (qResidue t).Coprime 8 ∧ qResidue t < 8 by decide) l
  have hua (i) (hi : i ∈ P) : u ≡ a i [MOD i] :=
    (hu.of_dvd (Finset.dvd_prod_of_mem (fun j => j) hi)).trans (hw i hi)
  have hc : u.Coprime (8*L) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_prod_right_iff]
    exact ⟨coprime_congr h₈ hlu.1,fun i hi => coprime_congr (hua i hi) (ha i hi).1⟩
  have hpos : 0 < L := Finset.prod_pos fun i hi => (hp i hi).1.pos
  obtain ⟨q,hq,hpr,hqu⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max N (max 2 (P.sup (fun i => i)))) (by positivity) hc
  refine ⟨q,by omega,hpr,by omega,?_,?_,?_⟩
  · intro h
    have : q ≤ P.sup (fun i => i) := Finset.le_sup (f := fun i => i) h
    omega
  · exact Eq.trans ((hqu.of_dvd (dvd_mul_right 8 L)).trans h₈) (Nat.mod_eq_of_lt hlu.2)
  · intro i hi
    apply (ha i hi).2
    exact ((hqu.of_dvd (dvd_mul_left L 8)).of_dvd
      (Finset.dvd_prod_of_mem (fun j => j) hi)).trans (hua i hi)

end TwistCompatibility.Elliptic.Redei
