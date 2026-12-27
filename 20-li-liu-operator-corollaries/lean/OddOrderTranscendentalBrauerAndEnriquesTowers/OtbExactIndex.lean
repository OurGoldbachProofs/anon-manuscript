import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbProjectiveFamily
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbResidueFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

structure Closed where
  E : Residue
  j : Branch ℓ
  x : E.K
  equation : x^ℓ = (rad D L j : E.K)
  generates : Algebra.adjoin ℚ {x} = ⊤

def size (p : Closed D L) : ℕ := p.E.dim

omit [Fact ℓ.Prime] in
theorem right_val : padicValRat D.t (rad D L none) = 1 := by
  rw [rad,Int.cast_natCast,padicValRat.of_nat,right_order,Nat.cast_one]

omit [Fact ℓ.Prime] in
theorem left_val (i : Fin ℓ) : padicValRat D.s (rad D L (some i)) = ↑(ℓ+L.length) := by
  let _ : Fact D.s.Prime := ⟨D.hs⟩
  have h := coefficient_pos D L
  rw [rad,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_natCast,Int.cast_pow,Int.cast_natCast,
    padicValRat.mul (pow_ne_zero _ (neg_ne_zero.mpr (by positivity))) (by positivity),
    padicValRat.pow,padicValRat.pow,padicValRat.neg,padicValRat.of_nat,padicValRat.of_nat,
    left_order,left_unit]
  simp

omit [Fact ℓ.Prime] in
theorem divides_norm {p n : ℕ} [Fact p.Prime] {j : Branch ℓ} {y : ℚ}
    (h : y^ℓ = (rad D L j : ℚ)^n) :
    (ℓ : ℤ) ∣ (n : ℤ) * padicValRat p (rad D L j) := by
  have e := congrArg (padicValRat p) h
  rw [padicValRat.pow,padicValRat.pow] at e
  exact ⟨_,e.symm⟩

omit [Fact ℓ.Prime] in
theorem obstruction {n : ℕ} {j : Branch ℓ} {y : ℚ}
    (h : y^ℓ = (rad D L j : ℚ)^n) : ℓ ∣ n * L.length := by
  cases j with
  | none =>
    let _ : Fact D.t.Prime := ⟨D.ht⟩
    have H := divides_norm D L (p := D.t) h
    rw [right_val,mul_one,Int.natCast_dvd_natCast] at H
    exact dvd_mul_of_dvd_left H _
  | some i =>
    let _ : Fact D.s.Prime := ⟨D.hs⟩
    have H := divides_norm D L (p := D.s) h
    rw [left_val,← Nat.cast_mul,Int.natCast_dvd_natCast,mul_add,
      Nat.dvd_add_right (dvd_mul_left _ _)] at H
    exact H

theorem rational_point (h : ℓ ∣ L.length) : Soluble D L ℚ := by
  obtain ⟨u,hu⟩ := h
  refine ⟨some ⟨0,(Fact.out : ℓ.Prime).pos⟩, (-(coefficient D L : ℚ))^(1+u), ?_⟩
  simp only [rad,pow_zero,mul_one,Int.cast_pow,Int.cast_neg,Int.cast_natCast]
  rw [← pow_mul,add_mul,one_mul,mul_comm u,hu]

theorem exact_divisibility : Soluble D L ℚ ↔ ℓ ∣ L.length := by
  refine ⟨?_,rational_point D L⟩
  rintro ⟨j,x,h⟩
  simpa only [one_mul] using obstruction D L (n := 1) (j := j) (y := x)
    (by rw [h,pow_one])

omit [Fact ℓ.Prime] in
theorem degree_constraint (P : Closed D L) : ℓ ∣ size D L P * L.length := by
  have h : P.x^ℓ = algebraMap ℚ P.E.K (rad D L P.j) := by
    rw [map_intCast,P.equation]
  exact obstruction D L (j := P.j) (norm_power h)

theorem all_degrees (h : ¬ℓ ∣ L.length) (P : Closed D L) : ℓ ∣ size D L P :=
  ((Fact.out : ℓ.Prime).dvd_mul.mp (degree_constraint D L P)).resolve_right h

theorem degree_prime_point : ∃ P : Closed D L, size D L P = ℓ := by
  have hl : ℓ.Prime := Fact.out
  let a : ℚ := rad D L none
  have hir : Irreducible (X^ℓ-C a) := by
    apply irreducible_X_pow_sub_C_of_prime hl
    intro x hx
    let _ : Fact D.t.Prime := ⟨D.ht⟩
    have h := divides_norm D L (n := 1) (p := D.t) (j := none) (y := x) (by rw [pow_one]; exact hx)
    rw [right_val,Nat.cast_one,one_mul] at h
    exact hl.not_dvd_one (by exact_mod_cast h)
  obtain ⟨E,u,hd,hu,hg⟩ := residue_root hir
  have he : u^ℓ = (rad D L none : E.K) := by
    simpa [a,sub_eq_zero] using hu
  exact ⟨⟨E,none,u,he,hg⟩,hd.trans (natDegree_X_pow_sub_C a)⟩

theorem exact_index (h : ¬ℓ ∣ L.length) :
    index (size D L) = ℓ ∧ ∀ z, (ℓ : ℤ) ∣ degree (size D L) z := by
  obtain ⟨P,hP⟩ := degree_prime_point D L
  have hu := index_dvd (size D L) P
  rw [hP] at hu
  have he := Nat.dvd_antisymm hu (dvd_index (all_degrees D L h))
  refine ⟨he,fun z => ?_⟩
  have ha := (exists_degree (size D L) (degree (size D L) z)).mp ⟨z,rfl⟩
  rwa [he] at ha

theorem all_prime_wall :
    (Soluble D L ℚ ↔ ℓ ∣ L.length) ∧ Soluble D L ℝ ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], Soluble D L ℚ_[p]) ∧
    (¬ℓ ∣ L.length → index (size D L) = ℓ) :=
  ⟨exact_divisibility D L,real_point D L,padic_point D L,fun h => (exact_index D L h).1⟩

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
