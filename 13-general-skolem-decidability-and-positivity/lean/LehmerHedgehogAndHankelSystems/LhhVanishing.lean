module
public import LehmerHedgehogAndHankelSystems.LhhParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma polynomial_radical_vanishes {P T : ℤ[X]} (h : radicand P = T^2)
    {f : PowerSeries ℤ} (hf : IsDimitrovSeries P f) (N : ℕ) (hn : T.natDegree < N) :
    (hankel N f).det = 0 := by
  have he := hf.2
  rw [h, Polynomial.coe_pow] at he
  have cut (A : ℤ[X]) (ha : A.natDegree < N) :
      (hankel N (A : PowerSeries ℤ)).det = 0 := by
    apply hankel_of_quotient (Q := 1) (A := A) (r := N) one_ne_zero
      (by rw [Polynomial.coe_one, one_mul]) (by simp) _ le_rfl
    exact degree_le_natDegree.trans_lt (by exact_mod_cast ha)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · rw [e]
    exact cut T hn
  rw [e, ← Polynomial.coe_neg]
  exact cut _ (by rwa [natDegree_neg])

lemma graeffe_expanded (Q : ℤ[X]) : graeffe (expand ℤ 2 Q) = Q^2 := by
  apply expand_injective (by decide : 0 < 2)
  rw [graeffe_spec, _root_.map_pow, expand_eq_comp_X_pow, comp_assoc, pow_comp, X_comp,
    neg_sq, ← sq]

lemma graeffe_squared (Q : ℤ[X]) : graeffe (Q^2) = graeffe Q ^ 2 := by
  apply expand_injective (by decide : 0 < 2)
  rw [graeffe_spec, pow_comp, _root_.map_pow, graeffe_spec, mul_pow]

theorem expanded_square (Q : ℤ[X]) :
    radicand (expand ℤ 2 Q) = (Q * graeffe Q)^2 := by
  rw [radicand, graeffe_expanded, graeffe_squared, mul_pow]

lemma normalized_dvd_equal {A B : ℤ[X]} (ha : A.coeff 0 = 1) (hb : B.coeff 0 = 1)
    (hd : A ∣ B) (hle : B.natDegree ≤ A.natDegree) : B = A := by
  obtain ⟨U,rfl⟩ := hd
  have hu : U.coeff 0 = 1 := by simpa [ha] using hb
  have a : A ≠ 0 := by intro h; simp [h] at ha
  have u : U ≠ 0 := by intro h; simp [h] at hu
  rw [natDegree_mul a u] at hle
  rw [eq_C_of_natDegree_eq_zero (show U.natDegree = 0 by omega), hu, C_1, mul_one]

lemma graeffe_primitive {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (ht : n.totient = m.totient) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (hz' : IsPrimitiveRoot (z^2) m) : graeffe (cyclotomic n ℤ) = cyclotomic m ℤ := by
  have hnp : 0 < n := by omega
  have hmp : 0 < m := by omega
  apply normalized_dvd_equal (cyclotomic_coeff_zero ℤ hm)
    (by rw [graeffe_constant, cyclotomic_coeff_zero ℤ hn, one_pow])
  · rw [cyclotomic_eq_minpoly hz' hmp]
    apply minpoly.isIntegrallyClosed_dvd (hz'.isIntegral hmp)
    rw [graeffe_eval, cyclotomic_eq_minpoly hz hnp, minpoly.aeval, zero_mul]
  exact (graeffe_degree _).trans (by rw [natDegree_cyclotomic, natDegree_cyclotomic, ht])

lemma graeffe_odd {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    graeffe (cyclotomic n ℤ) = cyclotomic n ℤ := by
  have hz := Complex.isPrimitiveRoot_exp n (by omega)
  exact graeffe_primitive hn hn rfl hz (hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho))

theorem cyclotomic_square {n : ℕ} (hn : 1 < n) :
    ∃ T : ℤ[X], radicand (cyclotomic n ℤ) = T^2 := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd m with he' | ho'
    · rw [Nat.mul_comm 2, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two
        (even_iff_two_dvd.mp he')]
      exact ⟨_,expanded_square _⟩
    by_cases hm : m = 1
    · subst m
      have e : graeffe (X+1) = 1-X := by
        apply expand_injective (by decide : 0 < 2)
        rw [graeffe_spec, _root_.map_sub, map_one, expand_X, add_comp, X_comp, one_comp]
        ring
      have e' : graeffe (1-X) = 1-X := by
        apply expand_injective (by decide : 0 < 2)
        rw [graeffe_spec, _root_.map_sub, map_one, expand_X, sub_comp, X_comp, one_comp]
        ring
      exact ⟨1-X, by rw [Nat.mul_one, cyclotomic_two, radicand, e, e', sq]⟩
    have hm' : 1 < m := by omega
    have hz := Complex.isPrimitiveRoot_exp (2*m) (by omega)
    have e := graeffe_primitive hn hm'
      (by rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho'), Nat.totient_two, one_mul]) hz
      (hz.pow (by omega) rfl)
    exact ⟨_, by rw [radicand, e, graeffe_odd hm' ho', ← sq]⟩
  exact ⟨_, by rw [radicand, graeffe_odd hn ho, graeffe_odd hn ho, ← sq]⟩

theorem cyclotomic_vanishing {n : ℕ} (hn : 1 < n) {f : PowerSeries ℤ}
    (hf : IsDimitrovSeries (cyclotomic n ℤ) f) :
    ∃ r, ∀ N ≥ r, (hankel N f).det = 0 := by
  obtain ⟨T,hT⟩ := cyclotomic_square hn
  exact ⟨T.natDegree+1, fun N h => polynomial_radical_vanishes hT hf N h⟩

theorem parity_classification {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P)
    (hw : HasWanderingRoot P) {f : PowerSeries ℤ} (hf : IsDimitrovSeries P f) :
    IsRational f ↔ P.comp (-X) = P := by
  constructor
  · exact fun hr => by_contra (fun ht => dimitrov_nonrational h0 hi ht hw hf hr)
  intro ht
  have e := expanded_square (contract 2 P)
  rw [even_contract ht] at e
  exact (kronecker_iff f).mpr ⟨_+1,fun N h => polynomial_radical_vanishes e hf N h⟩

#print axioms polynomial_radical_vanishes
#print axioms graeffe_expanded
#print axioms graeffe_squared
#print axioms expanded_square
#print axioms normalized_dvd_equal
#print axioms graeffe_primitive
#print axioms graeffe_odd
#print axioms cyclotomic_square
#print axioms cyclotomic_vanishing
#print axioms parity_classification

end LehmerHedgehogAndHankelSystems

