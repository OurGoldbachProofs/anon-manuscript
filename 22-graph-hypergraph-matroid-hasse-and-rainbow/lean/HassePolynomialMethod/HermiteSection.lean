import HassePolynomialMethod.ProductJets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

section SectionBasis
variable {R I T : Type*} [CommRing R]

open scoped Classical
theorem selector {S : Finset R} (h : Apart S) (w : R → ℕ) {a : R} (ha : a ∈ S)
    (k : ℕ) : ∃ P : R[X], ∀ b ∈ S, ∀ j < w b,
      (hasseDeriv j P).eval b = if b = a ∧ j = k then 1 else 0 := by
  let A := (X-C a) ^ w a
  let B := divisor (S.erase a) w
  have hc : IsCoprime A B := by
    apply IsCoprime.prod_right
    intro b hb
    exact (split_linear (h a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm)).pow
  obtain ⟨u,v,e⟩ := hc
  refine ⟨v * B * (X-C a)^k,?_⟩
  intro b hb j hj
  by_cases eq : b = a
  · subst b
    have dv : A ∣ v * B * (X-C a)^k - (X-C a)^k := by
      rw [← sub_one_mul,show v * B - 1 = -(u*A) by rw [← e]; ring]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_left _ _)) _
    have hv := (jet_dvd a (w a) _).mp dv j hj
    rw [map_sub,eval_sub,sub_eq_zero] at hv
    rw [hv,← taylor_coeff,taylor_pow,taylor_X_sub_C,coeff_X_pow]
    simp
  · have dv : (X-C b) ^ w b ∣ B := dvd_prod_of_mem (fun x => (X-C x)^w x)
        (mem_erase.mpr ⟨eq,hb⟩)
    rw [ite_eq_right (fun he => eq he.1)]
    exact (jet_dvd b _ _).mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv v) _) j hj

variable [Fintype I] [Fintype T]

/-- A right inverse on any selected set of mixed jets, even with holes. -/
theorem interpolate (S : I → Finset R) (hs : ∀ i, Apart (S i)) (w : I → R → ℕ)
    (a : T → I → R) (d : T → I → ℕ) (ha : ∀ t i, a t i ∈ S i)
    (hd : ∀ t i, d t i < w i (a t i))
    (hin : ∀ s t, (∀ i, a s i = a t i ∧ d s i = d t i) → s = t) :
    ∃ P : I → T → R[X], ∀ c : T → R, ∀ t, mixed c P (a t) (d t) = c t := by
  have h (i : I) (t : T) := selector (hs i) (w i) (ha t i) (d t i)
  choose P hP using h
  refine ⟨P,fun c t => ?_⟩
  unfold mixed
  rw [Fintype.sum_eq_single t]
  · rw [prod_eq_one,mul_one]
    exact fun i _ => (hP i t _ (ha t i) _ (hd t i)).trans (ite_eq_left ⟨rfl,rfl⟩)
  · intro s ne
    have hi := not_forall.mp (mt (hin t s) ne.symm)
    obtain ⟨i,hi⟩ := hi
    rw [prod_eq_zero (mem_univ i) ((hP i s _ (ha t i) _ (hd t i)).trans (ite_eq_right hi)),
      mul_zero]

/-- In particular every pattern of exceptional rows is realizable. -/
theorem exact_support [Nontrivial R] (S : I → Finset R) (hs : ∀ i, Apart (S i))
    (w : I → R → ℕ) (a : T → I → R) (d : T → I → ℕ) (ha : ∀ t i, a t i ∈ S i)
    (hd : ∀ t i, d t i < w i (a t i))
    (hin : ∀ s t, (∀ i, a s i = a t i ∧ d s i = d t i) → s = t)
    (H : Finset T) :
    ∃ (P : I → T → R[X]) (c : T → R), ∀ t, mixed c P (a t) (d t) ≠ 0 ↔ t ∈ H := by
  obtain ⟨P,h⟩ := interpolate S hs w a d ha hd hin
  refine ⟨P,fun t => if t ∈ H then 1 else 0,fun t => ?_⟩
  rw [h]
  simp
end SectionBasis

variable {R I T : Type*} [CommRing R] [Fintype I] [Fintype T]
variable [Nontrivial R] [DecidableEq R]

/-- Product of the off-corner powers gives the extremal separator. -/
def cornerAxis (S : Finset R) (w : R → ℕ) (z : R) := divisor (S.erase z) w

omit [Nontrivial R] in
theorem corner_unit {S : Finset R} (hs : Apart S) (w : R → ℕ) {z : R} (hz : z ∈ S) :
    IsUnit ((cornerAxis S w z).eval z) := by
  rw [cornerAxis,divisor,eval_prod]
  apply IsUnit.prod_iff.mpr
  intro a ha
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact IsUnit.pow _ (hs z hz a (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm)

omit [Nontrivial R] in
theorem corner_vanish (S : I → Finset R) (w : I → R → ℕ) (z a : I → R)
    (ha : ∀ i, a i ∈ S i) (hne : a ≠ z) (j : I → ℕ) (hj : ∀ i, j i < w i (a i)) :
    ∏ i, (hasseDeriv (j i) (cornerAxis (S i) (w i) (z i))).eval (a i) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hne)
  refine prod_eq_zero (mem_univ i) ((jet_dvd (a i) _ _).mp ?_ _ (hj i))
  exact dvd_prod_of_mem (fun x => (X - C x) ^ w i x) (mem_erase.mpr ⟨hi,ha i⟩)

theorem corner_degree (S : I → Finset R) (hs : ∀ i, Apart (S i)) (w : I → R → ℕ)
    (z : I → R) (hz : ∀ i, z i ∈ S i) (hw : ∀ i, w i (z i) = 1)
    (c : T → R) (P : I → T → R[X]) (atZ : mixed c P z 0 ≠ 0)
    (off : ∀ a, (∀ i, a i ∈ S i) → a ≠ z →
      ∀ j, (∀ i, j i < w i (a i)) → mixed c P a j = 0) :
    ∃ t, c t ≠ 0 ∧ (∑ i, ∑ a ∈ (S i).erase (z i), w i a) ≤ ∑ i, (P i t).natDegree := by
  classical
  let H (i : I) := cornerAxis (S i) (w i) (z i)
  let d (i : I) := ∑ a ∈ (S i).erase (z i), w i a
  let u := ∏ i, (H i).eval (z i)
  have hu : IsUnit u := IsUnit.prod_iff.mpr fun i _ => corner_unit (hs i) _ (hz i)
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  let a₀ := -(mixed c P z 0 * v)
  have h0 : a₀ * u + mixed c P z 0 = 0 := by
    unfold a₀
    rw [neg_mul,mul_assoc,hv,mul_one,neg_add_cancel]
  let C' : Option T → R := fun t => t.elim a₀ c
  let Q (i : I) (t : Option T) := t.elim (H i) (P i)
  have ht : normal S w C' Q d = 0 := by
    apply (rectangular S hs w C' Q).mpr _ d
    intro a ha j hj
    rw [mixed,Fintype.sum_option]
    change a₀ * (∏ i, (hasseDeriv (j i) (H i)).eval (a i)) + mixed c P a j = 0
    by_cases h : a = z
    · subst a
      have ej : j = 0 := by
        funext i
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by simpa only [hw] using hj i))
      rw [ej]
      simpa only [Pi.zero_apply,hasseDeriv_zero'] using h0
    · rw [off _ ha h j hj, show (∏ i, (hasseDeriv (j i) (H i)).eval (a i)) = 0 from
        corner_vanish S w z a ha h j hj,mul_zero,zero_add]
  have deg (i : I) : (divisor (S i) (w i)).natDegree = d i + 1 := by
    rw [divisor_degree,← sum_erase_add _ _ (hz i),hw]
  have top (i : I) : (H i %ₘ divisor (S i) (w i)).coeff (d i) = 1 := by
    have he : (H i).natDegree = d i := divisor_degree _ _
    rw [(modByMonic_eq_self_iff (divisor_monic _ _)).mpr
      (degree_lt_degree (by rw [deg,he]; omega)),← he]
    exact (divisor_monic _ _).coeff_natDegree
  rw [normal,tensor,Fintype.sum_option] at ht
  change a₀ * (∏ i, (H i %ₘ divisor (S i) (w i)).coeff (d i)) + normal S w c P d = 0 at ht
  simp only [top,prod_const_one,mul_one] at ht
  by_contra! hc
  have he : normal S w c P d = 0 := by
    apply sum_eq_zero
    intro t _
    by_cases hn : c t = 0
    · rw [hn,zero_mul]
    obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt (hc t hn)
    change (P i t).natDegree < d i at hi
    rw [prod_eq_zero (mem_univ i) (by
      change (P i t %ₘ divisor (S i) (w i)).coeff (d i) = 0
      rw [(modByMonic_eq_self_iff (divisor_monic _ _)).mpr
        (degree_lt_degree (by rw [deg]; omega))]
      exact coeff_eq_zero_of_natDegree_lt hi),mul_zero]
  rw [he,add_zero] at ht
  rw [ht,zero_mul,zero_add] at h0
  exact atZ h0

end HassePolynomialMethod
