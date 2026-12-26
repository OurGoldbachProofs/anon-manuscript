import AlgebraicLifting.EffectiveNS.BiForms

/-! Principal elimination by cancellation of leading terms in one coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

section UniqueFactorization

variable {R T : Type} [CommRing R] [UniqueFactorizationMonoid R]
  [CommRing T] [IsDomain T]

theorem prime_relation (φ : R →+* T) {a : R} (ha : a ≠ 0) (hz : φ a = 0) :
    ∃ p, Prime p ∧ φ p = 0 ∧ p ∣ a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a hua => exact ((hua.map φ).ne_zero hz).elim
  | h₃ a p hn hp ih =>
    rw [map_mul,mul_eq_zero] at hz
    rcases hz with h|h
    · exact ⟨p,hp,h,dvd_mul_right ..⟩
    obtain ⟨q,hq,he,hqa⟩ := ih hn h
    exact ⟨q,hq,he,dvd_mul_of_dvd_right hqa _⟩

variable [IsDomain R]

open Polynomial in
theorem principal_relation (φ : Polynomial R →+* T)
    (hc : ∀ a, φ (Polynomial.C a) = 0 → a = 0) :
    ∃ p, ∀ q, φ q = 0 ↔ p ∣ q := by
  classical
  by_cases h : ∃ n, ∃ q, φ q = 0 ∧ q ≠ 0 ∧ q.natDegree = n
  · obtain ⟨q,hq,hn,he⟩ := Nat.find_spec h
    obtain ⟨p,hp,hz,hd⟩ := prime_relation φ hn hq
    have hpos : 0 < p.natDegree := by
      by_contra! hm
      have heq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hm)
      rw [heq] at hz
      rw [hc _ hz,map_zero] at heq
      exact hp.ne_zero heq
    have hmin (s : Polynomial R) (hs : φ s = 0) (hn' : s ≠ 0) :
        p.natDegree ≤ s.natDegree :=
      (natDegree_le_of_dvd hd hn).trans (he.le.trans
        (Nat.find_min' h ⟨s,hs,hn',rfl⟩))
    refine ⟨p,fun s => ⟨?_,?_⟩⟩
    · intro hs
      induction s using WellFounded.induction (measure Polynomial.natDegree).wf with
      | h s ih =>
        by_cases hn' : s = 0
        · exact hn' ▸ dvd_zero _
        have hl := hmin s hs hn'
        have hlt := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hl (hpos.trans_le hl)
        have hdv := ih (p.cancelLeads s) hlt (by simp [cancelLeads,hs,hz])
        rw [cancelLeads,tsub_eq_zero_iff_le.mpr hl,pow_zero,mul_one] at hdv
        have hm := (dvd_sub_left (dvd_mul_left p
          (Polynomial.C s.leadingCoeff * Polynomial.X ^ (s.natDegree - p.natDegree)))).mp hdv
        rcases hp.dvd_or_dvd hm with h|h
        · have he' := (zero_dvd_iff.mp (hz ▸ map_dvd φ h :
            0 ∣ φ (Polynomial.C p.leadingCoeff)))
          exact (hp.ne_zero (leadingCoeff_eq_zero.mp (hc _ he'))).elim
        exact h
    rintro ⟨t,rfl⟩
    rw [map_mul,hz,zero_mul]
  refine ⟨0,fun s => ?_⟩
  rw [zero_dvd_iff]
  exact ⟨fun hs => by_contra fun hn => h ⟨_,s,hs,hn,rfl⟩,fun hs => hs ▸ map_zero _⟩

end UniqueFactorization

theorem principal_elimination {σ : Type} [DecidableEq σ] {T : Type} [CommRing T] [IsDomain T]
    (φ : MvPolynomial σ ℤ →+* T) (i : σ)
    (hi : ∀ q, φ q = 0 → i ∉ q.vars → q = 0) :
    ∃ p, ∀ q, φ q = 0 ↔ p ∣ q := by
  let e := (optionEquivLeft ℤ _).symm.trans (renameEquiv ℤ (Equiv.optionSubtypeNe i))
  have he (a : MvPolynomial {j // j ≠ i} ℤ) :
      e (Polynomial.C a) = rename Subtype.val a := by
    induction a using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p j hp => rw [map_mul,map_mul,hp,map_mul]; simp [e]
  have hc (a) (ha : (φ.comp e.toRingEquiv.toRingHom) (Polynomial.C a) = 0) : a = 0 := by
    apply Polynomial.C_injective
    apply e.injective
    rw [map_zero]
    apply hi (e (Polynomial.C a)) ha
    rw [he]
    intro hn
    obtain ⟨t,_,ht⟩ := mem_image.mp (vars_rename _ _ hn)
    exact t.property ht
  obtain ⟨p,hp⟩ := principal_relation _ hc
  refine ⟨e p,fun q => ?_⟩
  obtain ⟨a,rfl⟩ := e.surjective q
  rw [← (show (φ.comp e.toRingEquiv.toRingHom) a = φ (e a) from rfl), hp]
  exact (map_dvd_iff e).symm

end AlgebraicLifting.EffectiveNS.Biprojective
