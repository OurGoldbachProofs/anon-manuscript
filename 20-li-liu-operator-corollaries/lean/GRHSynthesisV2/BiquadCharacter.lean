module

/- The CRT test below generalizes the odd-prime witness of
GRHDeep.LogLSymbol (Apache-2.0) to every possible conductor drop. -/
public import GRHSynthesis.RealZeta

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2.Biquad
noncomputable section
open NumberField Ideal IntermediateField
open scoped Classical

local notation "𝔭" p => (span {(p : ℤ)} : Ideal ℤ)

open GRHApex GRHDeep GRHSynthesis DirichletCharacter

theorem odd_symbol {q : ℕ} (χ : DirichletCharacter ℂ q) {d : ℤ}
    (he : ∀ p : ℕ, p.Prime → χ p = (primeSymbol d p : ℂ)) (n : ℕ) (ho : Odd n) :
    χ n = (jacobiSym d n : ℂ) := by
  induction n using Nat.recOnMul with
  | zero => simp at ho
  | one => simp
  | prime p hp => rw [he p hp,primeSymbol,ite_eq_right (by rw [Nat.odd_iff] at ho; omega)]
  | mul m n hm hn =>
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp ho
    rw [Nat.cast_mul,map_mul,hm ha,hn hb,
      jacobiSym.mul_right' d (by rintro rfl; simp at ha) (by rintro rfl; simp at hb), Int.cast_mul]

theorem odd_test {D : ℤ} {p : ℕ} (hp : p.Prime) (hp' : p ≠ 2)
    (hd : p ∣ D.natAbs) (hs : ¬ p^2 ∣ D.natAbs) :
    ∃ n : ℕ, Odd n ∧ jacobiSym D n = -1 ∧ n ≡ 1 [MOD D.natAbs / p] := by
  obtain ⟨r,hr⟩ := hd
  have hpodd := hp.odd_of_ne_two hp'
  have hc : p.Coprime (4*r) :=
    ((Nat.coprime_two_right.mpr hpodd).pow_right 2).mul_right (hp.coprime_iff_not_dvd.mpr fun h => hs (by rw [hr,pow_two]; exact mul_dvd_mul_left _ h))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp')
  obtain ⟨n,hn,hm⟩ := Nat.chineseRemainder hc u.val 1
  have h4 : n % 4 = 1 := hm.of_dvd (dvd_mul_right _ _)
  have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)
  have hm0 : r ≠ 0 := by rintro rfl; simp [hr] at hs
  have he : jacobiSym (r:ℤ) n = 1 := by
    rw [jacobiSym.mod_right _ ho, Int.natAbs_natCast, show n % (4*r) = 1 % (4*r) from hm,
      Nat.mod_eq_of_lt (by omega : 1 < 4*r), jacobiSym.one_right]
  have ht : jacobiSym (n:ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff' n u.val p).mpr hn, ZMod.natCast_zmod_val]
    exact hu
  have hj : jacobiSym (D.natAbs:ℤ) n = -1 := by
    rw [hr, Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym.quadratic_reciprocity_one_mod_four' hpodd h4,he,ht,mul_one]
  refine ⟨n,ho,?_,by rw [hr,Nat.mul_div_cancel_left r hp.pos]; exact hm.of_dvd (dvd_mul_left _ _)⟩
  rcases Int.natAbs_eq D with e|e
  · exact e.symm ▸ hj
  · rw [e,jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four h4,one_mul]
    exact hj

theorem even_test (m : ℤ) (hm : m % 4 = 2 ∨ m % 4 = 3) :
    ∃ n : ℕ, Odd n ∧ jacobiSym m n = -1 ∧ n ≡ 1 [MOD 2 * m.natAbs] := by
  let n := 1 + 2 * m.natAbs
  have ho : Odd n := Nat.odd_iff.mpr (by unfold n; omega)
  have hn : n ≡ 1 [MOD 2 * m.natAbs] := by unfold n; simp [Nat.ModEq]
  refine ⟨n,ho,?_,hn⟩
  rcases hm with hm|hm
  · obtain ⟨k,hk⟩ : (2 : ℤ) ∣ m := by omega
    have hm' : m.natAbs = 2 * k.natAbs := by rw [hk,Int.natAbs_mul]; rfl
    have h8 : n % 8 = 5 := by unfold n; omega
    have ht : jacobiSym k n = 1 := by
      rw [jacobiSym.mod_right _ ho,show n % (4 * k.natAbs) = 1 by
        rw [show n = 1 + 4 * k.natAbs by unfold n; omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 1 < 4 * k.natAbs)],
        jacobiSym.one_right]
    rw [hk,jacobiSym.mul_left,ht,jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [Nat.odd_iff.mp ho,h8]
  · have hp : n % 4 = 3 := by unfold n; omega
    have hs : Odd m.natAbs := Nat.odd_iff.mpr (by omega)
    have he : jacobiSym (n:ℤ) m.natAbs = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1) (by unfold n; push_cast; rw [Int.add_mul_emod_self_right]),
        jacobiSym.one_left]
    rcases Int.natAbs_eq m with e|e
    · have ht : m.natAbs % 4 = 3 := by omega
      have hj : jacobiSym (m.natAbs:ℤ) n = -1 := by
        rw [jacobiSym.quadratic_reciprocity' hs ho,qrSign,ZMod.χ₄_nat_three_mod_four hp,
          jacobiSym.at_neg_one hs,ZMod.χ₄_nat_three_mod_four ht,he,mul_one]
      exact e.symm ▸ hj
    · have ht : m.natAbs % 4 = 1 := by omega
      have hj : jacobiSym (m.natAbs:ℤ) n = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho ht] at he
        exact he
      calc
        _ = jacobiSym (-(m.natAbs:ℤ)) n := congrArg (fun a => jacobiSym a n) e
        _ = -1 := by rw [jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four hp,hj,mul_one]

theorem conductor_test {D : ℤ} (hd : D.IsFundamentalDiscr)
    {p : ℕ} (hp : p.Prime) (h : p ∣ D.natAbs) :
    ∃ n : ℕ, Odd n ∧ jacobiSym D n = -1 ∧ n ≡ 1 [MOD D.natAbs / p] := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hd with ⟨hm,hf⟩ | ⟨hm,hf,he⟩
  · apply odd_test hp (by rintro rfl; omega) h
    rw [pow_two]
    exact Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hf) p hp
  · have hh : D = 4 * (D/4) := by omega
    have ht : D.natAbs = 4 * (D/4).natAbs := by
      exact (congrArg Int.natAbs hh).trans (Int.natAbs_mul 4 (D/4))
    rcases eq_or_ne p 2 with rfl | h2
    · obtain ⟨n,hno,hj,hn⟩ := even_test _ he
      refine ⟨n,hno,?_,?_⟩
      · calc
          _ = jacobiSym (4 * (D/4)) n := congrArg (fun a => jacobiSym a n) hh
          _ = -1 := by rw [jacobiSym.mul_left,jacobiSym.at_four hno,hj,one_mul]
      · rw [show D.natAbs / 2 = 2 * (D/4).natAbs by omega]
        exact hn
    · apply odd_test hp h2 h
      rw [ht]
      have hc : (p^2).Coprime 4 :=
        ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two h2)).pow_right 2).pow_left 2
      intro hx
      have hq := hc.dvd_of_dvd_mul_left hx
      rw [pow_two] at hq
      exact Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hf) p hp hq

/-- The full fundamental modulus is necessary even at the wild prime 2. -/
theorem primitive {D : ℤ} (hd : D.IsFundamentalDiscr)
    (χ : DirichletCharacter ℂ D.natAbs)
    (he : ∀ p : ℕ, p.Prime → χ p = (primeSymbol D p : ℂ)) : χ.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra h
  obtain ⟨k,hk⟩ := χ.conductor_dvd_level
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    rintro rfl; exact h (by simpa using hk.symm))
  have hd' : D.natAbs = p * (χ.conductor * m) := hk.trans (by rw [hm]; ring)
  obtain ⟨n,hn,hj,heq⟩ := conductor_test hd hp (by rw [hd']; exact dvd_mul_right _ _)
  rw [hd',Nat.mul_div_cancel_left _ hp.pos] at heq
  have h₁ : n ≡ 1 [MOD χ.conductor] :=
    heq.of_dvd (dvd_mul_right _ _)
  have hu : IsCoprime (n:ℤ) D.natAbs := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    apply (ZMod.isUnit_iff_coprime _ _).mp
    refine MulChar.apply_ne_zero_iff.mp (show χ n ≠ 0 from ?_)
    rw [odd_symbol χ he n hn,hj]
    norm_num
  have h₂ := χ.primitiveCharacter_apply_of_isCoprime hu
  rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff' n 1 χ.conductor).mpr h₁,
    Nat.cast_one, map_one, Int.cast_natCast, odd_symbol χ he n hn,hj] at h₂
  norm_num at h₂

variable {a b : ℕ} (χ : DirichletCharacter ℂ a)
    (ψ : DirichletCharacter ℂ b)

theorem product_primitive [NeZero a] [NeZero b] (hc : a.Coprime b) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) :
    (χ.mul ψ).IsPrimitive := by
  have : NeZero (a.lcm b) := ⟨by rw [hc.lcm_eq_mul]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let η := changeLevel (Nat.dvd_lcm_left a b) χ
  let θ := changeLevel (Nat.dvd_lcm_right a b) ψ
  have ha : η.conductor = a := by unfold η; rw [conductor_changeLevel]; exact hχ
  have hb : θ.conductor = b := by unfold θ; rw [conductor_changeLevel]; exact hψ
  have h₁ := (conductor_mul_dvd_lcm_conductor (η * θ) θ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  have h₂ := (conductor_mul_dvd_lcm_conductor (η * θ) η⁻¹).trans (Nat.lcm_dvd_mul _ _)
  rw [mul_inv_cancel_right, conductor_inv, ha,hb] at h₁
  rw [mul_right_comm,mul_inv_cancel,one_mul,conductor_inv,ha,hb] at h₂
  exact dvd_antisymm (χ.mul ψ).conductor_dvd_level
    (Nat.lcm_dvd (hc.dvd_of_dvd_mul_right h₁) (hc.symm.dvd_of_dvd_mul_right h₂))

theorem product_apply (hc : a.Coprime b) (p : ℕ) (hp : p.Prime) :
    χ.mul ψ p = χ p * ψ p := by
  by_cases hu : p ∣ a.lcm b
  · have hz {q : ℕ} (η : DirichletCharacter ℂ q) : p ∣ q ↔ η p = 0 := by
      rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd,not_not]
    rw [(hz _).mp hu, eq_comm, mul_eq_zero]
    rw [hc.lcm_eq_mul,hp.dvd_mul,hz χ,hz ψ] at hu
    exact hu
  · have hh : IsCoprime (p:ℤ) (a.lcm b) := by
      simpa [Int.isCoprime_iff_nat_coprime] using hp.coprime_iff_not_dvd.mpr hu
    rw [DirichletCharacter.mul,MulChar.mul_apply, ← Int.cast_natCast, changeLevel_eq_cast_of_dvd' _ _ hh,
      changeLevel_eq_cast_of_dvd' _ _ hh,Int.cast_natCast,Int.cast_natCast]

theorem character_exists (K : Type*) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 2) (hd : (discr K).IsFundamentalDiscr) :
    ∃ ξ : DirichletCharacter ℂ (discr K).natAbs, ξ.IsPrimitive ∧
      ∀ p : ℕ, p.Prime → ξ p = (primeSymbol (discr K) p : ℂ) := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hd.ne_zero⟩
  have ht := abs_discr_gt_two (K := K) (by omega)
  rw [← Int.natCast_natAbs] at ht
  rcases Int.natAbs_eq (discr K) with e|e
  · have hf : Int.IsFundamentalDiscr ((discr K).natAbs:ℤ) := by rw [← e]; exact hd
    obtain ⟨ξ,_,hξ⟩ := RQ.character_exists _ hf (by omega)
    rw [← e] at hξ
    exact ⟨ξ,primitive hd _ hξ,hξ⟩
  · obtain ⟨ξ,_,hξ,_,_⟩ := imaginary_quadratic_zeta K h e
    rw [← e] at hξ
    exact ⟨ξ,primitive hd _ hξ,hξ⟩

end
end GRHSynthesisV2.Biquad
