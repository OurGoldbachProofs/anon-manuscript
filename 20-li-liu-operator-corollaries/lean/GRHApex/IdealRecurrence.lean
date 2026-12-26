module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
namespace IQ
open NumberField Ideal

variable (K : Type*) [Field K] [NumberField K]

def ideals (n : ℕ) : Set (Ideal (𝓞 K)) := {I | absNorm I = n}

def coeff (n : ℕ) : ℂ := (ideals K n).ncard

def multiples (P : Ideal (𝓞 K)) (n : ℕ) := {I ∈ ideals K n | P ∣ I}

theorem finite_ideals (n : ℕ) : (ideals K n).Finite :=
  Ring.HasFiniteQuotients.finite_absNorm_eq n

theorem multiples_count (P : Ideal (𝓞 K)) {m : ℕ} (hm : 0 < m) (hP : absNorm P = m) (n : ℕ) :
    (multiples K P (m*n)).ncard = (ideals K n).ncard := by
  have hn : P ≠ 0 := fun e => by rw [e, map_zero] at hP; omega
  have h : multiples K P (m*n) = (P * ·) '' ideals K n := by
    ext I
    change absNorm I = m*n ∧ P ∣ I ↔ ∃ J, absNorm J = n ∧ P * J = I
    constructor
    · rintro ⟨hi,J,rfl⟩
      rw [map_mul, hP] at hi
      exact ⟨J,Nat.eq_of_mul_eq_mul_left hm hi,rfl⟩
    · rintro ⟨J,hJ,rfl⟩
      exact ⟨by rw [map_mul,hP,hJ],dvd_mul_right _ _⟩
  exact h ▸ Set.ncard_image_of_injective _ (mul_right_injective₀ hn)

theorem double_count {p n : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : absNorm P = p*p) :
    ((multiples K P (p*n)).ncard : ℂ) = if p ∣ n then coeff K (n/p) else 0 := by
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd,show p*n=p*p*(n/p) by rw [mul_assoc,Nat.mul_div_cancel' hd],
      multiples_count K P (by exact Nat.mul_pos hp.pos hp.pos) hP,coeff]
  · have he : multiples K P (p*n) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro I ⟨hi,h⟩
      change absNorm I = p*n at hi
      have hx := map_dvd absNorm h
      rw [hi,hP] at hx
      exact hd ((mul_dvd_mul_iff_left hp.pos.ne').mp hx)
    simp [hd,he]

theorem norm_p_square (h : Module.finrank ℚ K = 2) (p : ℕ) :
    absNorm (Ideal.span {(p : 𝓞 K)}) = p*p := by
  rw [absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, h]
  simp [pow_two,Int.natAbs_mul]

theorem below_prime (h : Module.finrank ℚ K = 2) {p n : ℕ} (hp : p.Prime)
    {I : Ideal (𝓞 K)} (hi : I ∈ ideals K (p*n)) :
    Ideal.span {(p : 𝓞 K)} ∣ I ∨ ∃ P ∈ ideals K p, P ∣ I := by
  change absNorm I = p*n at hi
  obtain ⟨P,hm,hu,hP⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I
    (hi.symm ▸ dvd_mul_right _ _)
  have hmem : (p : 𝓞 K) ∈ P := by
    have hx : (p : ℤ) ∈ P.under ℤ := hu.symm ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under_def,Ideal.mem_comap] using hx
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have hx := norm_p_square K h p
  rw [hJ,map_mul] at hx
  obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hp (m := 2) (i := absNorm P)).mp
    (by rw [pow_two,← hx]; exact dvd_mul_right _ _)
  interval_cases k
  · exact (hm.ne_top (absNorm_eq_one_iff.mp (by simpa using hk'))).elim
  · exact .inr ⟨P,by simpa [ideals] using hk',hP⟩
  · rw [pow_two] at hk'
    have he : absNorm J = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
      (by rw [← hk',hx,mul_one,hk'])
    rw [absNorm_eq_one_iff] at he
    left
    rw [hJ,he,Ideal.mul_top]
    exact hP

theorem divides_span {p : ℕ} {P : Ideal (𝓞 K)} (h : P ∈ ideals K p) :
    P ∣ Ideal.span {(p : 𝓞 K)} := by
  change absNorm P = p at h
  rw [← h,Ideal.dvd_iff_le]
  exact Ideal.span_singleton_absNorm_le P

theorem one_above (h : Module.finrank ℚ K = 2) {p n : ℕ} (hp : p.Prime)
    (h1 : (ideals K p).ncard = 1) : coeff K (p*n) = coeff K n := by
  obtain ⟨P,hP⟩ := Set.ncard_eq_one.mp h1
  have hm : P ∈ ideals K p := hP.symm ▸ Set.mem_singleton _
  have he : ideals K (p*n) = multiples K P (p*n) := by
    refine Set.Subset.antisymm (fun I hi => ⟨hi,?_⟩) (fun _ hi => hi.1)
    rcases below_prime K h hp hi with hd|⟨Q,hQ,hd⟩
    · exact (divides_span K hm).trans hd
    · rw [hP, Set.mem_singleton_iff] at hQ
      exact hQ ▸ hd
  rw [coeff,he,multiples_count K P hp.pos hm,coeff]

theorem none_above (h : Module.finrank ℚ K = 2) {p n : ℕ} (hp : p.Prime)
    (h0 : (ideals K p).ncard = 0) :
    coeff K (p*n) = if p ∣ n then coeff K (n/p) else 0 := by
  have he : ideals K (p*n) = multiples K (Ideal.span {(p : 𝓞 K)}) (p*n) := by
    refine Set.Subset.antisymm (fun I hi => ⟨hi,?_⟩) (fun _ hi => hi.1)
    rcases below_prime K h hp hi with hd|⟨Q,hQ,hd⟩
    · exact hd
    · rw [(Set.ncard_eq_zero (finite_ideals K p)).mp h0] at hQ
      exact hQ.elim
  rw [coeff,he,double_count K hp _ (norm_p_square K h p)]

theorem two_above (h : Module.finrank ℚ K = 2) {p n : ℕ} (hp : p.Prime)
    (h2 : (ideals K p).ncard = 2) :
    coeff K (p*n) + (if p ∣ n then coeff K (n/p) else 0) = coeff K n + coeff K n := by
  obtain ⟨P,Q,hne,hPQ⟩ := Set.ncard_eq_two.mp h2
  have hP : P ∈ ideals K p := hPQ.symm ▸ Set.mem_insert _ _
  have hQ : Q ∈ ideals K p := by simp [hPQ]
  have hu : ideals K (p*n) = multiples K P (p*n) ∪ multiples K Q (p*n) := by
    refine Set.Subset.antisymm (fun I hi => ?_) (fun _ hi => hi.elim (·.1) (·.1))
    rcases below_prime K h hp hi with hd|⟨R,hR,hd⟩
    · exact .inl ⟨hi,(divides_span K hP).trans hd⟩
    · rw [hPQ,Set.mem_insert_iff,Set.mem_singleton_iff] at hR
      rcases hR with rfl | rfl
      · exact .inl ⟨hi,hd⟩
      · exact .inr ⟨hi,hd⟩
  change absNorm P = p at hP
  change absNorm Q = p at hQ
  have hnd : ¬ P ∣ Q := by
    rintro ⟨J,rfl⟩
    rw [map_mul,hP] at hQ
    have he := Nat.eq_of_mul_eq_mul_left hp.pos (hQ.trans (mul_one p).symm)
    exact hne (by rw [absNorm_eq_one_iff.mp he, Ideal.mul_top])
  have hpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm (hP.symm ▸ hp))
  have hi : multiples K P (p*n) ∩ multiples K Q (p*n) = multiples K (P*Q) (p*n) := by
    ext I
    constructor
    · rintro ⟨⟨hx,hd⟩,_,J,rfl⟩
      obtain ⟨R,rfl⟩ := (hpr.dvd_or_dvd hd).resolve_left hnd
      exact ⟨hx,⟨R,by rw [mul_assoc,mul_left_comm]⟩⟩
    · rintro ⟨hx,hd⟩
      exact ⟨⟨hx,(dvd_mul_right _ _).trans hd⟩,hx,(dvd_mul_left _ _).trans hd⟩
  have he := Set.ncard_union_add_ncard_inter _ _
    ((finite_ideals K (p*n)).subset (show multiples K P (p*n) ⊆ _ from fun _ hi => hi.1))
    ((finite_ideals K (p*n)).subset (show multiples K Q (p*n) ⊆ _ from fun _ hi => hi.1))
  rw [← hu,hi,multiples_count K P hp.pos hP,multiples_count K Q hp.pos hQ] at he
  rw [← double_count K hp (P*Q) (by rw [map_mul,hP,hQ]),coeff,coeff]
  exact_mod_cast he

theorem recurrence (h : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (c : ℂ) (hc : c = 0 ∨ c = 1 ∨ c = -1) (he : coeff K p = 1 + c) (n : ℕ) :
    coeff K (p*n) + c * (if p ∣ n then coeff K (n/p) else 0) = (1+c) * coeff K n := by
  unfold coeff at he
  rcases hc with rfl | rfl | rfl
  · rw [one_above K h hp (by exact_mod_cast (he.trans (by norm_num) :
        ((ideals K p).ncard : ℂ) = 1))]
    ring
  · have ht : (ideals K p).ncard = 2 := by
      exact_mod_cast (he.trans (by norm_num) : ((ideals K p).ncard : ℂ) = 2)
    rw [one_mul,two_above K h hp ht]
    ring
  · have ht : (ideals K p).ncard = 0 := by
      exact_mod_cast (he.trans (by norm_num) : ((ideals K p).ncard : ℂ) = 0)
    rw [none_above K h hp ht]
    ring

end IQ
end
end GRHApex
