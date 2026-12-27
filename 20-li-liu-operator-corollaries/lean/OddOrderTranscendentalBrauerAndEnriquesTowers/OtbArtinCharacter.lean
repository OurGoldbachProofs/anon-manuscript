import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbProjectiveFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ)

instance conductorPrime : Fact D.r.Prime := ⟨D.hr⟩

def width : ℕ := (D.r - 1)/ℓ

omit [Fact ℓ.Prime] in
theorem width_mul : width D * ℓ = D.r - 1 :=
  Nat.div_mul_cancel (dvd_trans (dvd_mul_left _ _) D.hrank)

def base : ZMod D.r := (D.s : ZMod D.r)^width D

theorem base_primitive : IsPrimitiveRoot (base D) ℓ := by
  have h₁ : (D.s : ZMod D.r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp D.hsunit
  have h₂ : base D ^ ℓ = 1 := by
    rw [base,← pow_mul,width_mul,ZMod.pow_card_sub_one_eq_one h₁]
  have h₃ : base D ≠ 1 := by
    rw [base,← Nat.cast_pow,← Nat.cast_one (R := ZMod D.r),Ne,ZMod.natCast_eq_natCast_iff]
    exact D.hchar
  have hh := IsPrimitiveRoot.orderOf (base D)
  rwa [orderOf_eq_prime h₂ h₃] at hh

theorem residue_exp {x : ZMod D.r} (h : x ≠ 0) :
    ∃ i < ℓ, base D ^ i = x ^ width D :=
  (base_primitive D).eq_pow_of_pow_eq_one (by
    rw [← pow_mul,width_mul,ZMod.pow_card_sub_one_eq_one h])

def character (x : ZMod D.r) : ZMod ℓ :=
  if h : x ≠ 0 then (residue_exp D h).choose else 0

theorem character_spec {x : ZMod D.r} (h : x ≠ 0) {i : ℕ} :
    character D x = (i : ZMod ℓ) ↔ base D ^ i = x ^ width D := by
  obtain ⟨hj,he⟩ := (residue_exp D h).choose_spec
  have hv : base D ^ i = base D ^ (i%ℓ) := by
    conv => lhs; rw [← Nat.mod_add_div i ℓ,pow_add,pow_mul,(base_primitive D).pow_eq_one,
      one_pow,mul_one]
  rw [character,dite_eq_left h,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt hj]
  constructor
  · intro e
    rw [hv,← e,he]
  · intro e
    exact (base_primitive D).pow_inj hj (Nat.mod_lt i (Fact.out : ℓ.Prime).pos)
      (he.trans (e.symm.trans hv))

theorem character_val {x : ZMod D.r} (h : x ≠ 0) :
    base D ^ (character D x).val = x ^ width D :=
  (character_spec D h).mp (ZMod.natCast_zmod_val _).symm

theorem character_pow {x : ZMod D.r} (h : x ≠ 0) (n : ℕ) :
    character D (x^n) = n • character D x := by
  have he : base D ^ ((character D x).val*n) = (x^n)^width D := by
    rw [pow_mul,character_val D h,← pow_mul,mul_comm, pow_mul]
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul,mul_comm] using
    (character_spec D (pow_ne_zero n h)).mpr he

theorem character_mul {x y : ZMod D.r} (hx : x ≠ 0) (hy : y ≠ 0) :
    character D (x*y) = character D x + character D y := by
  have he : base D ^ ((character D x).val + (character D y).val) = (x*y)^width D := by
    rw [pow_add,character_val D hx,character_val D hy,mul_pow]
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using (character_spec D (mul_ne_zero hx hy)).mpr he

theorem character_neg_one : character D (-1) = 0 := by
  obtain ⟨a,ha⟩ := D.hrank
  have he : width D = 2*a := by
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : ℓ.Prime).pos
    rw [width_mul,ha]
    ring
  rw [← Nat.cast_zero (R := ZMod ℓ), character_spec D (neg_ne_zero.mpr one_ne_zero),
    pow_zero,he,pow_mul,neg_sq,one_pow,one_pow]

theorem character_product (S : Finset ℕ) (f : ℕ → ZMod D.r)
    (h : ∀ i ∈ S, f i ≠ 0) :
    character D (∏ i ∈ S, f i) = ∑ i ∈ S, character D (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty,← Nat.cast_zero (R := ZMod ℓ),
      character_spec D one_ne_zero, pow_zero,one_pow]
  | @insert a S ha ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert ha,character_mul D h.1 (Finset.prod_ne_zero_iff.mpr h.2),
      ih h.2,Finset.sum_insert ha]

theorem reciprocity {n : ℕ} (hn : ¬D.r ∣ n) :
    character D n = ∑ p ∈ n.primeFactors, n.factorization p • character D p := by
  have nh : n ≠ 0 := fun e => hn (e.symm ▸ dvd_zero _)
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (p : ZMod D.r) ≠ 0 :=
    fun e => hn (dvd_trans ((ZMod.natCast_eq_zero_iff ..).mp e) (Nat.dvd_of_mem_primeFactors h))
  conv => lhs; arg 2; rw [Nat.prod_primeFactors_pow_factorization nh,Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [character_product D _ _ (fun i hi => pow_ne_zero _ (hp i hi))]
  exact Finset.sum_congr rfl fun p h => character_pow D (hp p h) _

def mark : Branch ℓ → ℕ
  | none => D.t
  | some _ => D.s

omit [Fact ℓ.Prime] in
theorem mark_prime (j : Branch ℓ) : (mark D j).Prime := by
  cases j
  · exact D.ht
  · exact D.hs

omit [Fact ℓ.Prime] in
theorem mark_unit (j : Branch ℓ) : (mark D j : ZMod D.r) ≠ 0 := by
  have h : (D.s : ZMod D.r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp D.hsunit
  cases j
  · rw [mark,(ZMod.natCast_eq_natCast_iff ..).mpr D.hst]; exact h
  · exact h

theorem mark_pow (j : Branch ℓ) (k : ℕ) : character D ((mark D j : ZMod D.r)^k) = k := by
  rw [character_spec D (pow_ne_zero _ (mark_unit D j)),← pow_mul,mul_comm,pow_mul,base]
  cases j
  · rw [mark,(ZMod.natCast_eq_natCast_iff ..).mpr D.hst]
  · rfl

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
