module
public import CubicTwistsAndSumOfTwoCubes.CtcHeight
public import CubicTwistsAndSumOfTwoCubes.CtcTorsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma sign_count (n : ℕ) :
    sign n = -localThree n * (-1 : ℤ)^((n.primeFactors.filter fun p => p%3=2).card) := by
  rw [sign, ← Finset.prod_const, Finset.prod_filter]
  rfl

lemma local_two (n : ℕ) :
    (if 2 ∈ n.primeFactors then localAway 2 else 1) =
      if 2 ∣ n ∧ n ≠ 0 then -1 else 1 := by
  simp [Nat.mem_primeFactors, localAway, Nat.prime_two]

lemma prime_sign {p : ℕ} (hp : p.Prime) :
    sign p = -localThree p * localAway p := by
  rw [sign,hp.primeFactors,Finset.prod_singleton]

lemma square_sign {p : ℕ} (hp : p.Prime) :
    sign (p^2) = -localThree (p^2) * localAway p := by
  rw [sign,pow_two,Nat.primeFactors_mul hp.ne_zero hp.ne_zero,Finset.union_idempotent,
    hp.primeFactors,Finset.prod_singleton]

lemma inert_square {p : ℕ} (hp : p.Prime) (h : p%9 = 2 ∨ p%9 = 5) :
    sign p = 1 ∧ sign (p^2) = 1 := by
  rw [prime_sign hp,square_sign hp,localThree,localThree,localAway,Nat.pow_mod]
  have he : p%3 = 2 := by omega
  rcases h with h|h <;> rw [h,he] <;> decide

lemma sylvester_sign {p : ℕ} (hp : p.Prime) (h : p%9 = 4 ∨ p%9 = 7 ∨ p%9 = 8) :
    sign p = -1 := by
  rw [prime_sign hp,localThree,localAway]
  rcases h with h|h|h
  · rw [h,show p%3=1 by omega]; decide
  · rw [h,show p%3=1 by omega]; decide
  · rw [h,show p%3=2 by omega]; decide

lemma free_iff (n : ℕ) :
    CubeFree n ↔ 0 < n ∧ ∀ p ∈ n.primeFactors, n.factorization p < 3 := by
  refine ⟨fun h => ⟨h.1, fun p hp => h.2 p (Nat.prime_of_mem_primeFactors hp)⟩,
    fun ⟨hn,h⟩ => ⟨hn,fun p hp => ?_⟩⟩
  by_cases e : p ∣ n
  · exact h p (Nat.mem_primeFactors.mpr ⟨hp,e,hn.ne'⟩)
  · rw [Nat.factorization_eq_zero_of_not_dvd e]; decide

theorem residue_wall :
    CubeFree 4 ∧ CubeFree 58 ∧ 4 % 27 = 58 % 27 ∧ 4 % 9 = 58 % 9 ∧
    sign 4 = 1 ∧ sign 58 = -1 := by
  rw [free_iff,free_iff]
  decide +kernel

theorem no_mod_nine (f : ℕ → ℤ) : ¬∀ n, CubeFree n → 3 ≤ n → sign n = f (n%9) := by
  intro h
  obtain ⟨h₄,h₅,_,e,a,b⟩ := residue_wall
  rw [h 4 h₄ (by decide),e,← h 58 h₅ (by decide),b] at a
  contradiction

lemma bsd_parity (D : StrongBSD) {n : ℕ} (h : CubeFree n) :
    (-1 : ℤ)^D.rank n = sign n := by
  rw [← D.bsd n h, ← D.functional n h, D.localProduct n h]

theorem cube_for_negative_sign (D : StrongBSD) {n : ℕ} (hf : CubeFree n)
    (hs : sign n = -1) : 0 < D.rank n ∧ D.central n = 0 ∧ SumCubes n := by
  have hr : 0 < D.rank n := by
    by_contra! he
    rw [← bsd_parity D hf,Nat.eq_zero_of_le_zero he] at hs
    norm_num at hs
  refine ⟨hr,(D.value n hf).mpr (by rwa [D.bsd n hf]), ?_⟩
  obtain ⟨P,hP⟩ := (D.mordellWeil n hf).mp hr
  apply (sum_iff_point hf.1).mpr
  exact ⟨P,fun e => hP (by rw [e]; simp)⟩

theorem sums_at_rank (D : StrongBSD) {n : ℕ} (hf : CubeFree n) (hn : 3 ≤ n) :
    SumCubes n ↔ D.central n = 0 := by
  rw [sum_iff_infinite hf hn,D.value n hf,D.bsd n hf, D.mordellWeil n hf]

theorem negative_minimum {D : StrongBSD} (G : EffectiveGenerators D) {n : ℕ}
    (hf : CubeFree n) (hs : sign n = -1) :
    ∃ x y : ℚ, x^3+y^3=n ∧ (max (H x) (H y))^2 ≤ 36 * (G.ceiling n)^3 :=
  effective_minimum G hf (cube_for_negative_sign D hf hs).1

end CubicTwistsAndSumOfTwoCubes
