module

public import EffectiveRothLehmerAndPisot.AbelianDyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

open IntermediateField

lemma abelian_twist {x ζ : K} {n : ℕ} (hn : 0 < n) (hz : ζ ^ n = 1) :
    logHeight₁ (ζ * x) = logHeight₁ x ∧ (IsOfFinOrder (ζ * x) ↔ IsOfFinOrder x) := by
  have hh : (ζ * x) ^ n = x ^ n := by rw [mul_pow,hz,one_mul]
  constructor
  · have h := congrArg logHeight₁ hh
    rw [logHeight₁_pow, logHeight₁_pow] at h
    exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) h
  · exact ⟨fun h => IsOfFinOrder.of_pow (hh ▸ h.pow) hn.ne',
      fun h => IsOfFinOrder.of_pow (hh.symm ▸ h.pow) hn.ne'⟩

lemma abelian_nontorsion_frobenius (σ : K ≃ₐ[ℚ] K) {x : K} (hx : x ≠ 0)
    (hnt : ¬ IsOfFinOrder x) : σ x ≠ x ^ 2 := by
  intro he
  have hpow (j : ℕ) : (σ ^ j) x = x ^ (2 ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, he, ← pow_mul, pow_succ']
  have hf := hpow (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at hf
  have hm : 1 < (2:ℕ) ^ orderOf σ := one_lt_pow₀ (by decide) (orderOf_pos σ).ne'
  apply hnt
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ orderOf σ - 1, Nat.sub_pos_of_lt hm, ?_⟩
  apply mul_right_cancel₀ hx
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hm.le, ← hf]

lemma abelian_fixed_descent {ζ x : K} (σ : K ≃ₐ[ℚ] K) (hσ : σ ζ = -ζ)
    (hx : x ∈ ℚ⟮ζ⟯) (he : σ x = x) : x ∈ ℚ⟮ζ ^ 2⟯ := by
  let F := ℚ⟮ζ ^ 2⟯
  have hz : ζ ^ 2 ∈ F := mem_adjoin_simple_self _ _
  have hd (y : K) (hy : y ∈ ℚ⟮ζ⟯) : ∃ a ∈ F, ∃ b ∈ F, y = a + ζ*b ∧ σ y = a - ζ*b := by
    change y ∈ (ℚ⟮ζ⟯).toSubalgebra at hy
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _)] at hy
    induction hy using Algebra.adjoin_induction with
    | mem u hu =>
      obtain rfl := Set.mem_singleton_iff.mp hu
      exact ⟨0,F.zero_mem,1,F.one_mem,by simp,by simp [hσ]⟩
    | algebraMap r => exact ⟨_,F.algebraMap_mem r,0,F.zero_mem,by simp,by simp⟩
    | add _ _ _ _ ih ik =>
      obtain ⟨a,ha,b,hb,hc,hd⟩ := ih
      obtain ⟨c,hc',d,hd',hf,hg⟩ := ik
      refine ⟨a+c, F.add_mem ha hc', b+d, F.add_mem hb hd', ?_, ?_⟩
      · rw [hc,hf]; ring
      · rw [map_add,hd,hg]; ring
    | mul _ _ _ _ ih ik =>
      obtain ⟨a,ha,b,hb,hc,hd⟩ := ih
      obtain ⟨c,hc',d,hd',hf,hg⟩ := ik
      refine ⟨a*c + ζ^2*(b*d), F.add_mem (F.mul_mem ha hc') (F.mul_mem hz (F.mul_mem hb hd')),
        a*d+b*c, F.add_mem (F.mul_mem ha hd') (F.mul_mem hb hc'), ?_, ?_⟩
      · rw [hc,hf]; ring
      · rw [map_mul,hd,hg]; ring
  obtain ⟨a,ha,b,_,h1,h2⟩ := hd x hx
  rw [he] at h2
  have ea : x = a := by linear_combination (h1 + h2) / 2
  rw [ea]
  exact ha

lemma abelian_odd_reduction {m : ℕ} {ζ : K} (hm : Odd m) (hz : ζ ^ m = -1) :
    ℚ⟮ζ⟯ ≤ ℚ⟮ζ ^ 2⟯ := by
  obtain ⟨r,hr⟩ := hm
  apply adjoin_simple_le_iff.mpr
  have h : (ζ ^ 2) ^ (r+1) = -ζ := by
    rw [← pow_mul, show 2 * (r+1) = m + 1 by lia, pow_succ, hz, neg_one_mul]
  have hf : (ζ^2) ^ (r+1) ∈ ℚ⟮ζ ^ 2⟯ := pow_mem (mem_adjoin_simple_self _ _) (r+1)
  rw [h] at hf
  simpa using (ℚ⟮ζ ^ 2⟯).neg_mem hf

lemma abelian_cyclotomic_action [Normal ℚ K] {ζ : K} {n : ℕ} (hn : 0 < n)
    (hz : IsPrimitiveRoot ζ n) {t : ℕ} (ht : Nat.Coprime t n) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ζ = ζ ^ t := by
  let : NeZero n := ⟨hn.ne'⟩
  have h := Polynomial.cyclotomic.irreducible_rat hn
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _)
  rw [← (hz.pow_of_coprime t ht).minpoly_eq_cyclotomic_of_irreducible h,
    hz.minpoly_eq_cyclotomic_of_irreducible h, minpoly.aeval]

lemma abelian_odd_bound [Normal ℚ K] {n : ℕ} (hn : Odd n)
    {ζ x : K} (hz : IsPrimitiveRoot ζ n) (hx : x ∈ ℚ⟮ζ⟯) (h0 : x ≠ 0)
    (hnt : ¬ IsOfFinOrder x) :
    (Module.finrank ℚ K : ℝ) * Real.log 5 ≤ 12 * logHeight₁ x := by
  have hp : 0 < n := hn.pos
  let : NeZero n := ⟨hp.ne'⟩
  obtain ⟨σ,hσ⟩ := abelian_cyclotomic_action hp hz (Nat.coprime_two_left.mpr hn)
  have hd : (x ^ 2) ^ 4 ≠ (σ x) ^ 4 := by
    rw [pow_right_comm, ← map_pow, ne_comm]
    exact abelian_nontorsion_frobenius σ (pow_ne_zero _ h0)
      (fun h => hnt (h.of_pow (by decide)))
  have h := abelian_unramified _ _ hd (abelian_dyadic hz σ (.inr rfl) (.inl hσ) hx)
  rw [logHeight₁_pow, abelian_height_conjugate] at h
  norm_num at h
  linarith only [h]

lemma abelian_even_bound {n : ℕ} [NeZero n] {ζ x : K} (hz : IsPrimitiveRoot ζ n)
    (hx : x ∈ ℚ⟮ζ⟯) (σ : K ≃ₐ[ℚ] K) (hσ : σ ζ = -ζ)
    (hd : x ^ 2 ≠ (σ x) ^ 2) :
    (Module.finrank ℚ K : ℝ) * Real.log 5 ≤ 12 * logHeight₁ x := by
  have h := abelian_dyadic hz σ (t := 1) (.inl rfl) (.inr (by simpa using hσ)) hx
  rw [pow_one] at h
  have hl := abelian_ramified _ _ hd h
  rw [abelian_height_conjugate] at hl
  have hc := Real.log_le_log (by norm_num : (0:ℝ) < 5) (by norm_num : (5:ℝ) ≤ 2 ^ 3)
  rw [Real.log_pow] at hc
  norm_num at hc
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)), hl]

theorem abelian_cyclotomic_lower [Normal ℚ K] {n : ℕ} (hn : 0 < n)
    {ζ x : K} (hz : IsPrimitiveRoot ζ n) (hx : x ∈ ℚ⟮ζ⟯) (h0 : x ≠ 0)
    (hnt : ¬ IsOfFinOrder x) :
    (Module.finrank ℚ K : ℝ) * Real.log 5 ≤ 12 * logHeight₁ x := by
  induction n using Nat.strong_induction_on generalizing ζ x with
  | ind n ih =>
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨m,hm⟩ := he
      have hp : 0 < m := by lia
      have hl : m < n := by lia
      have hs : IsPrimitiveRoot (ζ ^ 2) m := hz.pow hn (by lia)
      have hz2 : ζ ^ m = -1 :=
        (hz.pow hn (a := m) (b := 2) (by lia)).eq_neg_one_of_two_right
      rcases Nat.even_or_odd m with hme|hmo
      · have hC : Nat.Coprime (m+1) n := by
          rw [show n = 2*m by lia]
          refine (Nat.coprime_two_right.mpr hme.add_one).mul_right ?_
          rw [Nat.add_comm, Nat.coprime_add_self_left]
          exact Nat.coprime_one_left _
        obtain ⟨σ,hσ⟩ := abelian_cyclotomic_action hn hz hC
        rw [pow_succ, hz2, neg_one_mul] at hσ
        by_cases hd : x ^ 2 = (σ x) ^ 2
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with heq|heq
          · exact ih _ hl hp hs (abelian_fixed_descent σ hσ hx heq.symm) h0 hnt
          · have ht := abelian_twist (x := x) hn hz.pow_eq_one
            rw [← ht.1]
            refine ih _ hl hp hs (abelian_fixed_descent σ hσ
              ((ℚ⟮ζ⟯).mul_mem (mem_adjoin_simple_self _ _) hx) ?_)
              (mul_ne_zero (hz.ne_zero hn.ne') h0) (mt ht.2.mp hnt)
            have hneg : σ x = -x := by simpa using congrArg Neg.neg heq.symm
            rw [map_mul, hσ, hneg, neg_mul_neg]
        · let : NeZero n := ⟨hn.ne'⟩
          exact abelian_even_bound hz hx σ hσ hd
      · exact ih _ hl hp hs (abelian_odd_reduction hmo hz2 hx) h0 hnt
    · exact abelian_odd_bound ho hz hx h0 hnt

theorem amoroso_dvornicich {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x : K} (h0 : x ≠ 0) (hnt : ¬ IsOfFinOrder x) :
    Real.log 5 / 12 ≤ logHeight₁ x / (Module.finrank ℚ K : ℝ) := by
  have := IsCyclotomicExtension.isGalois {n} ℚ K
  have hz := IsCyclotomicExtension.zeta_spec n ℚ K
  have ht := adjoin_eq_top_of_algebra ℚ _ (IsCyclotomicExtension.adjoin_primitive_root_eq_top
    (A := ℚ) hz)
  have h := abelian_cyclotomic_lower (NeZero.pos n) hz (x := x) (by rw [ht]; trivial) h0 hnt
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact (div_le_div_iff₀ (by norm_num) hd).mpr (by linarith only [h])

#print axioms abelian_twist
#print axioms abelian_nontorsion_frobenius
#print axioms abelian_fixed_descent
#print axioms abelian_odd_reduction
#print axioms abelian_cyclotomic_action
#print axioms abelian_odd_bound
#print axioms abelian_even_bound
#print axioms abelian_cyclotomic_lower
#print axioms amoroso_dvornicich

end EffectiveRothLehmerAndPisot

