import AffineShiftedStrip.GlobalSlope
import AffineShiftedStrip.AffineOperator

namespace AffineShiftedStrip.Places
open Polynomial Finset Singular
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {h A : K[X]}

theorem unit_residue :
    IsUnit (AdjoinRoot.mk h A) ↔ IsCoprime A h := by
  constructor
  · intro u
    obtain ⟨x,hx⟩ := u.exists_right_inv
    obtain ⟨B,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← map_mul, ← map_one (AdjoinRoot.mk h), AdjoinRoot.mk_eq_mk] at hx
    obtain ⟨C,hC⟩ := hx
    exact ⟨B,-C,by linear_combination hC⟩
  rintro ⟨B,C,he⟩
  apply IsUnit.of_mul_eq_one (AdjoinRoot.mk h B)
  have hm := congrArg (AdjoinRoot.mk h) he
  simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,mul_zero,add_zero,map_one,mul_comm] using hm

/-- A monic translate of the usual remainder system. -/
def residues (hh : h.Monic) : Monics K h.natDegree ≃ AdjoinRoot h :=
  Equiv.ofBijective (fun A => AdjoinRoot.mk h A.val) (by
    constructor
    · intro a b he
      apply Subtype.ext
      by_contra ne
      have da : a.1.degree = h.degree := by
        rw [degree_eq_natDegree a.2.1.ne_zero,degree_eq_natDegree hh.ne_zero,a.2.2]
      have db : b.1.degree = h.degree := by
        rw [degree_eq_natDegree b.2.1.ne_zero,degree_eq_natDegree hh.ne_zero,b.2.2]
      exact (not_lt.mpr (degree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp he) (sub_ne_zero.mpr ne)))
        ((degree_sub_lt_left (da.trans db.symm) a.2.1.ne_zero
          (a.2.1.leadingCoeff.trans b.2.1.leadingCoeff.symm)).trans_eq da)
    · intro z
      obtain ⟨A,rfl⟩ := AdjoinRoot.mk_surjective z
      have hl := degree_modByMonic_lt A hh
      refine ⟨⟨h + A %ₘ h,hh.add_of_left hl,natDegree_add_eq_left_of_degree_lt hl⟩,?_⟩
      change AdjoinRoot.mk h (h + A %ₘ h) = AdjoinRoot.mk h A
      rw [modByMonic_eq_sub_mul_div,map_add,map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,
        sub_zero,zero_add])

variable [Fintype K]

def totient (h : K[X]) : ℝ := Nat.card (AdjoinRoot h)ˣ

omit [Fintype K] in
theorem unit_count (hh : h.Monic) [Fintype (Monics K h.natDegree)] :
    totient h = ∑ a : Monics K h.natDegree, if IsCoprime a.1 h then (1:ℝ) else 0 := by
  let e : {a : Monics K h.natDegree // IsCoprime a.1 h} ≃ (AdjoinRoot h)ˣ :=
    Equiv.ofBijective (fun a => (unit_residue.mpr a.2).unit) (by
      constructor
      · intro a b he
        exact Subtype.ext ((residues hh).injective (congrArg Units.val he))
      · intro u
        obtain ⟨a,ha⟩ := (residues hh).surjective (u:AdjoinRoot h)
        have hu : IsUnit (AdjoinRoot.mk h a.val) := ha.symm ▸ u.isUnit
        exact ⟨⟨a,unit_residue.mp hu⟩,Units.ext ha⟩)
  rw [totient, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← sum_filter,sum_const, nsmul_eq_mul, mul_one]

theorem totient_pos (hh : h.Monic) : 0 < totient h := by
  let : Fintype (Monics K h.natDegree) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  let : Fintype (AdjoinRoot h) := Fintype.ofEquiv _ (residues hh)
  unfold totient
  rw [Nat.card_eq_fintype_card]
  positivity

variable (s : Finset (Place K))

omit [Fintype K] in
theorem coprime_test (hh : h ≠ 0) (hs : ∀ P, deg P ≤ h.natDegree → P ∈ s) :
    IsCoprime A h ↔ ∀ i ∈ slopeSet (divOn s h), ¬ polyAt s i ∣ A := by
  constructor
  · intro co i hi ha
    exact i.1.2.2.not_isUnit (co.isRelPrime ha (mem_filter.mp hi).2)
  intro avoid
  apply IsRelPrime.isCoprime
  apply IsRelPrime.symm
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hh]
  intro P hp ha prime
  let Q : Place K := ⟨normalize P,monic_normalize prime.ne_zero,
    (normalize_associated P).symm.irreducible prime.irreducible⟩
  have hq : Q.1 ∣ h := (normalize_associated P).dvd.trans hp
  let i : s := ⟨Q,hs Q (natDegree_le_of_dvd hq hh)⟩
  exact avoid i (mem_filter.mpr ⟨mem_univ _,hq⟩) ((normalize_associated P).dvd.trans ha)

theorem totient_product (hh : h.Monic) (hs : ∀ P, deg P ≤ h.natDegree → P ∈ s) :
    totient h = (Fintype.card K:ℝ)^h.natDegree *
      ∏ i ∈ slopeSet (divOn s h), (1-1/normOn s i) := by
  let : Fintype (Monics K h.natDegree) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  let U := slopeSet (divOn s h)
  have eq (a : Monics K h.natDegree) :
      (if IsCoprime a.val h then (1:ℝ) else 0) =
        ∏ i ∈ U, (1 - if polyAt s i ∣ a.val then (1:ℝ) else 0) := by
    rw [coprime_test s hh.ne_zero hs]
    have he (i : s) : (1 - if polyAt s i ∣ a.val then (1:ℝ) else 0) =
        if ¬ polyAt s i ∣ a.val then 1 else 0 := by
      by_cases hi : polyAt s i ∣ a.val <;> simp [hi]
    simp only [he, prod_ite_zero, prod_const_one]
    unfold U
    split_ifs <;> rfl
  have ind (a : Monics K h.natDegree) (t : Finset s) :
      (∏ i ∈ t, if polyAt s i ∣ a.1 then (1:ℝ) else 0) =
      if ∀ i ∈ t, polyAt s i ∣ a.1 then (1:ℝ) else 0 := by
    rw [prod_ite_zero (f := fun _ => (1:ℝ)), prod_const_one]
    split_ifs <;> rfl
  rw [unit_count hh]
  simp only [eq,prod_sub,prod_const_one,mul_one,ind]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro t ht
  have sub : t ⊆ U := mem_powerset.mp ht
  have cp := coprime_family (s := t) (P := polyAt s)
    (Subtype.val_injective.comp Subtype.val_injective).injOn
    (fun i _ => i.1.2.1) (fun i _ => i.1.2.2)
  have mon := monic_prod_of_monic t (polyAt s) (fun i _ => i.1.2.1)
  have hd := natDegree_le_of_dvd (prod_dvd_of_coprime cp
    (show ∀ i ∈ t, polyAt s i ∣ h from fun _ hi => (mem_filter.mp (sub hi)).2)) hh.ne_zero
  have count := monic_multiple h.natDegree mon
  rw [ite_eq_left hd, pow_sub₀ _ (by positivity) hd,
    natDegree_prod_of_monic _ _ (fun i _ => i.1.2.1)] at count
  have equiv (a : Monics K h.natDegree) : (∀ i ∈ t, polyAt s i ∣ a.1) ↔
      (∏ i ∈ t, polyAt s i) ∣ a.1 :=
    ⟨prod_dvd_of_coprime cp, fun e i hi => (dvd_prod_of_mem _ hi).trans e⟩
  simp only [equiv, ← mul_sum, count,prod_div_distrib,prod_const_one]
  change _ = _ * (_ * (1 / ∏ i ∈ t, (Fintype.card K:ℝ)^(polyAt s i).natDegree))
  rw [prod_pow_eq_pow_sum]
  ring

theorem norm_totient (hh : h.Monic) (hs : ∀ P, deg P ≤ h.natDegree → P ∈ s) :
    normPhi (normOn s) (divOn s h) = (Fintype.card K:ℝ)^h.natDegree / totient h := by
  rw [eq_div_iff (totient_pos hh).ne',totient_product s hh hs,normPhi,← prod_filter,
    mul_left_comm,slopeSet,← prod_mul_distrib]
  refine (congrArg (fun x : ℝ => (Fintype.card K:ℝ)^h.natDegree * x) ?_).trans (mul_one _)
  apply prod_eq_one
  intro i _
  have hs' : 1 < normOn s i := lt_of_lt_of_le (by norm_num) (norm_ge i.1)
  have hpos : 0 < normOn s i := by linarith
  have hne : 0 < normOn s i-1 := by linarith
  unfold ratio
  field_simp

theorem singular_totient (hh : h.Monic) :
    ordinaryInf h ≤ (Fintype.card K:ℝ)^h.natDegree / totient h := by
  let t := table K (max 1 h.natDegree)
  have ht (P : Place K) (hp : deg P ≤ max 1 h.natDegree) : P ∈ t := (mem_table P _).mpr hp
  rw [← norm_totient t hh (fun P hp => ht P (hp.trans (le_max_right _ _)))]
  exact upper_bound t hh.ne_zero ht

end
end AffineShiftedStrip.Places
