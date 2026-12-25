import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

variable {ι : Type} {p : ℕ} {a e : ι → ℕ}

/-- The bases have no common prime divisor. -/
def Primitive (x : ι → ℕ) : Prop := ∀ q : ℕ, q.Prime → ∃ i, ¬q ∣ x i

structure Lift (ι : Type) where
  h : ℕ
  m : ι → ℕ
  u : ι → ℕ
  s : ι → ℕ

def Lift.bases (l : Lift ι) (p : ℕ) (i : ι) := p ^ l.s i * l.u i

structure Valid (p : ℕ) (a e : ι → ℕ) (l : Lift ι) : Prop where
  free : ∀ i, ¬p ∣ l.u i
  primitive : Primitive l.u
  minM : ∃ i, l.m i = 0
  minS : ∃ i, l.s i = 0
  balance : ∀ i, l.h + l.m i = a i + l.s i * e i

theorem Valid.candidate {l : Lift ι} (v : Valid p a e l) :
    (∃ i, a i = l.h + l.m i) ∧ ∀ i, l.h + l.m i - a i = l.s i * e i := by
  obtain ⟨i, hi⟩ := v.minS
  exact ⟨⟨i, by simpa [hi] using (v.balance i).symm⟩, fun j => by rw [v.balance, Nat.add_sub_cancel_left]⟩

theorem Valid.reconstruct {l : Lift ι} (v : Valid p a e l) (hp : p.Prime) :
    (∀ i, l.bases p i ≠ 0) ∧ Primitive (l.bases p) := by
  constructor
  · intro i
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero)
      (fun h => v.free i (h.symm ▸ dvd_zero p))
  · intro q hq
    by_cases h : q = p
    · obtain ⟨i, hi⟩ := v.minS
      exact ⟨i, by simpa [h, Lift.bases, hi] using v.free i⟩
    · obtain ⟨i, hi⟩ := v.primitive q hq
      refine ⟨i, fun hd => ?_⟩
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact h ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
      · exact hi hd

theorem normalize [Finite ι] (p : ℕ) (hp : p.Prime) (a e x : ι → ℕ)
    (hx : ∀ i, x i ≠ 0) (hpr : Primitive x) :
    ∃ l : Lift ι, Valid p a e l ∧ l.bases p = x := by
  let s (i : ι) := (x i).factorization p
  let u (i : ι) := ordCompl[p] (x i)
  have hu (i : ι) : ¬p ∣ u i := Nat.not_dvd_ordCompl hp (hx i)
  obtain ⟨k, hk⟩ := hpr p hp
  have : Nonempty ι := ⟨k⟩
  let v (i : ι) := a i + s i * e i
  obtain ⟨j, hj⟩ := Finite.exists_min v
  refine ⟨⟨v j, fun i => v i - v j, u, s⟩,
    ⟨hu, ?_, ⟨j, Nat.sub_self _⟩, ⟨k, Nat.factorization_eq_zero_of_not_dvd hk⟩,
      fun i => Nat.add_sub_of_le (hj i)⟩, funext fun i => Nat.ordProj_mul_ordCompl_eq_self _ _⟩
  intro q hq
  obtain ⟨i, hi⟩ := hpr q hq
  exact ⟨i, fun hd => hi (hd.trans (Nat.ordCompl_dvd _ _))⟩

theorem lift_injective {l r : Lift ι} (hp : p.Prime) (vl : Valid p a e l) (vr : Valid p a e r)
    (hh : l.bases p = r.bases p) : l = r := by
  have hu : l.u = r.u := by
    funext i
    have he := congrArg (fun z => ordCompl[p] z) (congrFun hh i)
    simpa only [Lift.bases, Nat.ordCompl_pow_mul_of_not_dvd _ hp (vl.free i),
      Nat.ordCompl_pow_mul_of_not_dvd _ hp (vr.free i)] using he
  have hs : l.s = r.s := by
    funext i
    have he := congrFun hh i
    unfold Lift.bases at he
    rw [hu] at he
    have h0 : r.u i ≠ 0 := fun h => vr.free i (h.symm ▸ dvd_zero p)
    exact Nat.pow_right_injective hp.two_le (mul_right_cancel₀ h0 he)
  have hm (i : ι) : l.h + l.m i = r.h + r.m i := by rw [vl.balance, vr.balance, hs]
  obtain ⟨i, hi⟩ := vl.minM
  obtain ⟨j, hj⟩ := vr.minM
  have hh' : l.h = r.h := by
    have h₁ := hm i
    have h₂ := hm j
    omega
  have hm' : l.m = r.m := funext fun k => Nat.add_left_cancel (hh' ▸ hm k)
  cases l
  cases r
  simp_all only


def SignedSum [Fintype ι] (p : ℕ) (σ : ι → ℤ) (a e x : ι → ℕ) : ℤ :=
  ∑ i, σ i * (p : ℤ) ^ a i * (x i : ℤ) ^ e i

theorem normalized_sum [Fintype ι] {l : Lift ι} (v : Valid p a e l) (σ : ι → ℤ) :
    SignedSum p σ a e (l.bases p) = (p : ℤ) ^ l.h * SignedSum p σ l.m e l.u := by
  unfold SignedSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : (p : ℤ) ^ l.h * p ^ l.m i = p ^ a i * (p ^ l.s i) ^ e i := by
    rw [← pow_add, v.balance, pow_add, pow_mul]
  unfold Lift.bases
  push_cast
  rw [mul_pow]
  linear_combination -(σ i * (l.u i : ℤ) ^ e i) * hv

/-- An actual bijection for arbitrary signed triples, and even for arbitrary finite
index sets. All signs (including from odd powers of negative bases) are in σ. -/
theorem h_lift [Fintype ι] (hp : p.Prime) (σ : ι → ℤ) (a e : ι → ℕ) :
    Function.Bijective
      (fun l : {l : Lift ι // Valid p a e l ∧ SignedSum p σ l.m e l.u = 0} =>
        (⟨l.val.bases p, (l.property.1.reconstruct hp).1, (l.property.1.reconstruct hp).2, by
          rw [normalized_sum l.property.1, l.property.2, mul_zero]⟩ :
          {x : ι → ℕ // (∀ i, x i ≠ 0) ∧ Primitive x ∧ SignedSum p σ a e x = 0})) := by
  constructor
  · intro l r h
    exact Subtype.ext (lift_injective hp l.property.1 r.property.1 (congrArg Subtype.val h))
  · intro x
    obtain ⟨l, hl, he⟩ := normalize p hp a e x.val x.property.1 x.property.2.1
    have hh := x.property.2.2
    rw [← he, normalized_sum hl] at hh
    have h0 : (p : ℤ) ^ l.h ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    exact ⟨⟨l, hl, (mul_eq_zero.mp hh).resolve_left h0⟩, Subtype.ext he⟩


variable {q : ℕ} {b : ι → ℕ}

def MixedSum [Fintype ι] (p q : ℕ) (σ : ι → ℤ) (a b e x : ι → ℕ) : ℤ :=
  SignedSum p (fun i => σ i * (q : ℤ) ^ b i) a e x

def assemble (q : ℕ) (l r : Lift ι) : Lift ι := {l with u := r.bases q}

theorem assemble_valid {l r : Lift ι} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (vl : Valid p a e l) (vr : Valid q b e r) (hu : l.u = r.u) :
    Valid p a e (assemble q l r) := by
  refine ⟨?_, (vr.reconstruct hq).2, vl.minM, vl.minS, vl.balance⟩
  intro i hi
  rcases hp.dvd_mul.mp hi with h | h
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  · exact vl.free i (by rw [hu]; exact h)

theorem mixed_sum [Fintype ι] {l r : Lift ι} (σ : ι → ℤ)
    (vl : Valid p a e (assemble q l r)) (vr : Valid q b e r) :
    MixedSum p q σ a b e ((assemble q l r).bases p) =
      (p : ℤ) ^ l.h * (q : ℤ) ^ r.h * MixedSum p q σ l.m r.m e r.u := by
  have swap (v x : ι → ℕ) :
      MixedSum p q σ l.m v e x = SignedSum q (fun i => σ i * (p : ℤ) ^ l.m i) v e x := by
    unfold MixedSum SignedSum
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [mul_assoc, swap]
  unfold MixedSum
  rw [normalized_sum vl]
  change (p : ℤ) ^ l.h * MixedSum p q σ l.m b e (r.bases q) = _
  rw [swap, normalized_sum vr]

/-- With two primes the same prime-free bases u must occur in both records.
Their two minimum indices may differ. -/
theorem mixed_h_lift [Fintype ι] (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (σ : ι → ℤ) (a b e : ι → ℕ) :
    Function.Bijective
      (fun t : {t : Lift ι × Lift ι // Valid p a e t.1 ∧ Valid q b e t.2 ∧ t.1.u = t.2.u ∧
          MixedSum p q σ t.1.m t.2.m e t.2.u = 0} =>
        let v := assemble_valid hp hq hpq t.property.1 t.property.2.1 t.property.2.2.1
        (⟨(assemble q t.val.1 t.val.2).bases p, (v.reconstruct hp).1, (v.reconstruct hp).2, by
          rw [mixed_sum σ v t.property.2.1, t.property.2.2.2, mul_zero]⟩ :
          {x : ι → ℕ // (∀ i, x i ≠ 0) ∧ Primitive x ∧ MixedSum p q σ a b e x = 0})) := by
  constructor
  · rintro ⟨⟨l, r⟩, vl, vr, hu, _⟩ ⟨⟨l', r'⟩, vl', vr', hu', _⟩ hh
    have hl := lift_injective hp (assemble_valid hp hq hpq vl vr hu)
      (assemble_valid hp hq hpq vl' vr' hu') (congrArg Subtype.val hh)
    have hr : r = r' := lift_injective hq vr vr' (congrArg Lift.u hl)
    refine Subtype.ext (Prod.ext ?_ hr)
    have upd (s t : Lift ι) (h : s.u = t.u) : {assemble q s t with u := t.u} = s := by
      simp [assemble, ← h]
    exact (upd l r hu).symm.trans
      ((congrArg (fun s => {s with u := r.u}) hl).trans (by rw [hr]; exact upd l' r' hu'))
  · intro x
    obtain ⟨l, vl, hl⟩ := normalize p hp a e x.val x.property.1 x.property.2.1
    have h0 (i : ι) : l.u i ≠ 0 := fun h => vl.free i (h.symm ▸ dvd_zero p)
    obtain ⟨r, vr, hr⟩ := normalize q hq b e l.u h0 vl.primitive
    let k := {l with u := r.u}
    have vk : Valid p a e k := by
      refine ⟨fun i hd => vl.free i ?_, vr.primitive, vl.minM, vl.minS, vl.balance⟩
      rw [← hr]
      exact dvd_mul_of_dvd_right hd _
    have va := assemble_valid hp hq hpq vk vr rfl
    have he : (assemble q k r).bases p = x.val := by simpa [assemble, k, hr] using hl
    have hz := x.property.2.2
    rw [← he, mixed_sum σ va vr] at hz
    have hn : (p : ℤ) ^ k.h * (q : ℤ) ^ r.h ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
        (pow_ne_zero _ (by exact_mod_cast hq.ne_zero))
    exact ⟨⟨⟨k, r⟩, vk, vr, rfl, (mul_eq_zero.mp hz).resolve_left hn⟩, Subtype.ext he⟩

theorem normalized_primitive {l : Lift ι} (hp : p.Prime) (v : Valid p a e l) :
    Primitive (fun i => p ^ l.m i * l.u i ^ e i) := by
  intro q hq
  by_cases heq : q = p
  · obtain ⟨i, hi⟩ := v.minM
    refine ⟨i, ?_⟩
    dsimp only
    rw [heq, hi, pow_zero, one_mul]
    exact fun h => v.free i (hp.dvd_of_dvd_pow h)
  · obtain ⟨i, hi⟩ := v.primitive q hq
    refine ⟨i, fun h => ?_⟩
    rcases hq.dvd_mul.mp h with h | h
    · exact heq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    · exact hi (hq.dvd_of_dvd_pow h)

theorem mixed_primitive {l r : Lift ι} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (vl : Valid p a e l) (vr : Valid q b e r) (hu : l.u = r.u) :
    Primitive (fun i => p ^ l.m i * (q ^ r.m i * r.u i ^ e i)) := by
  intro t ht
  by_cases heq : t = p
  · obtain ⟨i, hi⟩ := vl.minM
    refine ⟨i, ?_⟩
    dsimp only
    rw [heq, hi, pow_zero, one_mul, ← hu]
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
    · exact vl.free i (hp.dvd_of_dvd_pow h)
  · obtain ⟨i, hi⟩ := normalized_primitive hq vr t ht
    refine ⟨i, fun h => ?_⟩
    rcases ht.dvd_mul.mp h with h | h
    · exact heq ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h))
    · exact hi h

theorem coprime_triple {x y z : ℕ} (he : x + y = z)
    (h : ∀ t : ℕ, t.Prime → ¬(t ∣ x ∧ t ∣ y ∧ t ∣ z)) :
    x.Coprime y ∧ x.Coprime z ∧ y.Coprime z := by
  have hc : x.Coprime y := Nat.coprime_of_dvd fun t ht hx hy =>
    h t ht ⟨hx, hy, he ▸ dvd_add hx hy⟩
  rw [← he, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
  exact ⟨hc, hc, hc.symm⟩

#print axioms assemble_valid
#print axioms mixed_sum
#print axioms mixed_h_lift
#print axioms normalized_primitive
#print axioms mixed_primitive
#print axioms coprime_triple
#print axioms Valid.candidate
#print axioms Valid.reconstruct
#print axioms normalize
#print axioms lift_injective
#print axioms normalized_sum
#print axioms h_lift
end PowerSumCert
