module

public import GRHApex.Ankeny
public import GRHDeep.LogLSymbol

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open GRHPillars GRHDeep
open scoped Classical

/-- The least integer where the character takes a value other than zero
or one is prime. The minimum is over all naturals. -/
theorem ankeny_least (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ IsLeast {n : ℕ | χ n ≠ 0 ∧ χ n ≠ 1} p ∧
      (p:ℝ) ≤ 2 * 10^36 * Real.log (3 * (q:ℝ))^2 := by
  obtain ⟨r,_,hr,hr',hb⟩ := ankeny hg q hq χ hχ
  let S := {n : ℕ | χ n ≠ 0 ∧ χ n ≠ 1}
  have hrS : r ∈ S := ⟨hr,hr'⟩
  let p := sInf S
  have hp : p ∈ S := Nat.sInf_mem ⟨r,hrS⟩
  refine ⟨p,?_,⟨hp,fun _ hn => Nat.sInf_le hn⟩,(Nat.cast_le.mpr (Nat.sInf_le hrS)).trans hb⟩
  have hp0 : p ≠ 0 := by
    have hc := (ZMod.isUnit_iff_coprime p q).mp (MulChar.apply_ne_zero_iff.mp hp.1)
    intro he
    rw [he, Nat.coprime_zero_left] at hc
    omega
  have hp1 : p ≠ 1 := fun he => hp.2 (by rw [he, Nat.cast_one, map_one])
  have hsmall (a : ℕ) (ha : a < p) (hn : χ a ≠ 0) : χ a = 1 :=
    by_contra fun he => ha.not_ge (Nat.sInf_le (s := S) ⟨hn,he⟩)
  by_contra h
  obtain ⟨a,b,ha,hb',he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ p)).mp h
  have hn := hp.1
  have hu := hp.2
  rw [← he, Nat.cast_mul, map_mul] at hn hu
  exact hu (by rw [hsmall a ha (left_ne_zero_of_mul hn),
    hsmall b hb' (right_ne_zero_of_mul hn), one_mul])

/-- Ankeny's least quadratic nonresidue, with a prime attaining the
minimum over all integers n ≥ 0. -/
theorem least_quadratic_nonresidue (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ r : ℕ, r.Prime ∧ IsLeast {n : ℕ | legendreSym p n = -1} r ∧
      (r:ℝ) ≤ 2 * 10^36 * Real.log (3 * (p:ℝ))^2 := by
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      (by intro a b; simp)).mpr
    exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; omega)
  have hs : {n : ℕ | legendreSym p n = -1} = {n : ℕ | χ n ≠ 0 ∧ χ n ≠ 1} := by
    ext n
    have he : χ n = (legendreSym p n : ℂ) := by
      simp [χ, MulChar.ringHomComp_apply, legendreSym]
    simp only [Set.mem_ofPred_eq, he]
    rw [jacobiSym.legendreSym.to_jacobiSym]
    rcases jacobiSym.trichotomy n p with h|h|h <;> norm_num [h]
  rw [hs]
  exact ankeny_least hg p (by omega) χ hχ

theorem quadratic_nonresidue (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ r : ℕ, r.Prime ∧ legendreSym p r = -1 ∧
      (r:ℝ) ≤ 2 * 10^36 * Real.log (3 * (p:ℝ))^2 := by
  obtain ⟨r,hr,he,hb⟩ := least_quadratic_nonresidue hg p hp
  exact ⟨r,hr,he.1,hb⟩

/-- Covers every nonsquare fundamental discriminant, without restrictions
on sign. The witness can be required to be odd. -/
theorem discriminant_nonresidue (hg : PrimitiveGRH) (D : ℤ) (hs : ¬ IsSquare D)
    (hd : Squarefree D.natAbs ∨ ∃ d : ℤ, D = 4*d ∧ Squarefree d.natAbs) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ primeSymbol D r = -1 ∧
      (r:ℝ) ≤ 2 * 10^37 * Real.log (3 * (D.natAbs:ℝ))^2 := by
  have hD : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h => hs ⟨0,by simp [h]⟩)
  have : NeZero (4 * D.natAbs) := ⟨by positivity⟩
  obtain ⟨r,hr,hn,he,hb⟩ := ankeny hg (4 * D.natAbs) (by omega)
    (Symbol.character D) (Symbol.nonprincipal D hs hd)
  rw [Symbol.character_nat, Symbol.oddValue] at hn he
  have ho : Odd r := by_contra fun h => hn (ite_eq_right h)
  rw [ite_eq_left ho] at hn he
  refine ⟨r,hr,ho,?_,hb.trans ?_⟩
  · rw [primeSymbol, ite_eq_right (show r ≠ 2 by intro h; subst r; revert ho; decide)]
    rcases jacobiSym.trichotomy D r with h|h|h
    · exact (hn (by simp [h])).elim
    · exact (he (by simp [h])).elim
    · exact h
  · have h1 : (1:ℝ) ≤ D.natAbs := by exact_mod_cast Nat.pos_of_ne_zero hD
    have hl : 1 ≤ Real.log (3 * (D.natAbs:ℝ)) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_three])
    have ht : Real.log (3 * (↑(4 * D.natAbs : ℕ):ℝ)) ≤
        3 * Real.log (3 * (D.natAbs:ℝ)) := by
      rw [show 3 * (↑(4 * D.natAbs : ℕ):ℝ) = 2^2 * (3 * (D.natAbs:ℝ)) by push_cast; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith only [hl,Real.log_two_lt_d9]
    have hp : 0 ≤ Real.log (3 * (↑(4 * D.natAbs : ℕ):ℝ)) :=
      Real.log_nonneg (by push_cast; linarith)
    calc
      _ ≤ 2 * 10^36 * (3 * Real.log (3 * (D.natAbs:ℝ)))^2 := by gcongr
      _ ≤ _ := by linarith only [sq_nonneg (Real.log (3 * (D.natAbs:ℝ)))]

/-- The minimum here allows 2 and uses the supplementary law at 2. -/
theorem least_discriminant_nonresidue (hg : PrimitiveGRH) (D : ℤ) (hs : ¬ IsSquare D)
    (hd : Squarefree D.natAbs ∨ ∃ d : ℤ, D = 4*d ∧ Squarefree d.natAbs) :
    ∃ r : ℕ, IsLeast {p : ℕ | p.Prime ∧ primeSymbol D p = -1} r ∧
      (r:ℝ) ≤ 2 * 10^37 * Real.log (3 * (D.natAbs:ℝ))^2 := by
  obtain ⟨p,hp,_,he,hb⟩ := discriminant_nonresidue hg D hs hd
  let S := {n : ℕ | n.Prime ∧ primeSymbol D n = -1}
  have h : p ∈ S := ⟨hp,he⟩
  exact ⟨sInf S,⟨Nat.sInf_mem ⟨p,h⟩,fun _ hn => Nat.sInf_le hn⟩,
    (Nat.cast_le.mpr (Nat.sInf_le h)).trans hb⟩

end
end GRHApex
