import AffineShiftedStrip.SeriesBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open scoped Classical
open Polynomial

variable {K : Type*} [Field K] {ι : Type*}

theorem coprime_family {P : ι → K[X]} {s : Finset ι}
    (hinj : Set.InjOn P s) (hm : ∀ i ∈ s, (P i).Monic)
    (hi : ∀ i ∈ s, Irreducible (P i)) :
    (s : Set ι).Pairwise (Function.onFun IsCoprime P) := by
  intro i his j hjs hij
  apply (hi i his).coprime_iff_not_dvd.mpr
  intro hd
  exact hij (hinj his hjs (eq_of_monic_of_associated (hm i his) (hm j hjs)
    ((hi i his).associated_of_dvd (hi j hjs) hd)))

theorem divisor_budget {P : ι → K[X]} {s : Finset ι}
    (hinj : Set.InjOn P s) (hm : ∀ i ∈ s, (P i).Monic)
    (hi : ∀ i ∈ s, Irreducible (P i)) {h : K[X]} (hn : h ≠ 0)
    (hd : ∀ i ∈ s, P i ∣ h) : s.card ≤ h.natDegree := by
  have hle := natDegree_le_of_dvd (prod_dvd_of_coprime (coprime_family hinj hm hi) hd) hn
  rw [natDegree_prod _ _ (fun i hi' => (hm i hi').ne_zero)] at hle
  refine le_trans ?_ hle
  simpa using (sum_le_sum (s := s) (f := fun _ => 1) (g := fun i => (P i).natDegree)
    (fun i hx => (hi i hx).natDegree_pos))

variable [Fintype K]

theorem prime_count {P : ι → K[X]} {s : Finset ι}
    (hinj : Set.InjOn P s) (hm : ∀ i ∈ s, (P i).Monic)
    (hi : ∀ i ∈ s, Irreducible (P i)) :
    CountBound (Fintype.card K) (fun i => (P i).natDegree) s := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hq : 1 < (Fintype.card K)^n := one_lt_pow₀ Fintype.one_lt_card hn
  let t := s.filter fun i => (P i).natDegree = n
  have hsub : (t : Set ι) ⊆ s := fun _ h => (mem_filter.mp h).1
  have hd (i : ι) (hit : i ∈ t) : P i ∣ X ^ (Fintype.card K)^n - X := by
    rw [← Nat.card_eq_fintype_card, ← (hi i (hsub hit)).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
      (mem_filter.mp hit).2]
  have hc := prod_dvd_of_coprime ((coprime_family hinj hm hi).mono hsub) hd
  have ht := natDegree_le_of_dvd hc (X_pow_sub_X_ne_zero hq)
  rw [natDegree_prod _ _ (fun i hit => (hm i (hsub hit)).ne_zero),
    natDegree_X_pow_sub_X hq, sum_congr rfl (fun i hit => (mem_filter.mp hit).2),
    sum_const,smul_eq_mul] at ht
  exact ht

abbrev Monics (K : Type*) [Field K] (r : ℕ) :=
  {p : K[X] // p.Monic ∧ p.natDegree = r}

def monicEquiv (K : Type*) [Field K] (r : ℕ) : Monics K r ≃ (Fin r → K) :=
  (monicEquivDegreeLT r).trans (degreeLTEquiv K r).toEquiv

theorem monic_card (r : ℕ) [Fintype (Monics K r)] :
    Fintype.card (Monics K r) = (Fintype.card K)^r := by
  rw [Fintype.card_congr (monicEquiv K r)]
  simp

theorem monic_multiple (r : ℕ) [Fintype (Monics K r)] {D : K[X]} (hD : D.Monic) :
    (∑ u : Monics K r, if D ∣ u.1 then (1:ℝ) else 0) =
      if D.natDegree ≤ r then (Fintype.card K : ℝ)^(r - D.natDegree) else 0 := by
  by_cases hle : D.natDegree ≤ r
  · rw [ite_eq_left hle]
    let : Fintype (Monics K (r-D.natDegree)) := Fintype.ofEquiv _ (monicEquiv K _).symm
    let f (u : Monics K (r-D.natDegree)) : Monics K r :=
      ⟨D * u.1, hD.mul u.2.1, by rw [natDegree_mul hD.ne_zero u.2.1.ne_zero, u.2.2,
        Nat.add_sub_of_le hle]⟩
    rw [← sum_filter,show (Fintype.card K : ℝ)^(r - D.natDegree) =
      ∑ _u : Monics K (r-D.natDegree), (1:ℝ) by simp [monic_card]]
    symm
    refine sum_bij (fun u _ => f u) (fun u _ => mem_filter.mpr ⟨mem_univ _,dvd_mul_right D _⟩)
      ?_ ?_ (by intros; rfl)
    · intro u _ v _ e
      exact Subtype.ext (mul_left_cancel₀ hD.ne_zero (congrArg Subtype.val e))
    · intro u hu
      obtain ⟨v,hv⟩ := (mem_filter.mp hu).2
      have hv0 : v ≠ 0 := right_ne_zero_of_mul (by rw [← hv]; exact u.2.1.ne_zero)
      have hmv : v.Monic := by
        have he := u.2.1.leadingCoeff
        rw [hv,leadingCoeff_mul,hD.leadingCoeff,one_mul] at he
        exact he
      have hnv : v.natDegree = r-D.natDegree := by
        have he := u.2.2
        rw [hv,natDegree_mul hD.ne_zero hv0] at he
        omega
      exact ⟨⟨v,hmv,hnv⟩,mem_univ _,Subtype.ext hv.symm⟩
  · rw [ite_eq_right hle]
    apply sum_eq_zero
    intro u _
    apply ite_eq_right
    intro hd
    exact hle ((natDegree_le_of_dvd hd u.2.1.ne_zero).trans_eq u.2.2)

theorem polynomial_masses [Fintype ι] (P : ι → K[X])
    (hinj : Function.Injective P) (hm : ∀ i, (P i).Monic)
    (hi : ∀ i, Irreducible (P i)) (h c : ι → Prop)
    (r : ℕ) [Fintype (Monics K r)] :
    (∑ u : Monics K r, S (fun i => (Fintype.card K:ℝ)^(P i).natDegree) c
      (fun i => h i ∨ P i ∣ u.1)) =
    PowerSeries.coeff r (masses (Fintype.card K)
      (fun i => (Fintype.card K:ℝ)^(P i).natDegree) (fun i => (P i).natDegree) h c) := by
  apply multiple_count _ _ _ _ _ _ (fun (u : Monics K r) i => P i ∣ u.1)
  intro t
  have hmul := monic_multiple r (monic_prod_of_monic t P (fun i _ => hm i))
  rw [natDegree_prod _ _ (fun i _ => (hm i).ne_zero)] at hmul
  refine Eq.trans ?_ hmul
  refine sum_congr rfl fun u _ => ?_
  have he : (∀ i ∈ t, P i ∣ u.1) ↔ (∏ i ∈ t, P i) ∣ u.1 :=
    ⟨prod_dvd_of_coprime (coprime_family hinj.injOn (fun i _ => hm i) (fun i _ => hi i)),
      fun hd i hit => (dvd_prod_of_mem P hit).trans hd⟩
  simp only [he]

end Singular
end AffineShiftedStrip
