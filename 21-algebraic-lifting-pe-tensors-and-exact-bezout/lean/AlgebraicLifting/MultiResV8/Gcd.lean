import AlgebraicLifting.MultiResV8.Degree

/-! The critical Macaulay map has primitive maximal minors as a family. Its maximal-minor gcd is the integral resultant up to sign. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical

theorem degree_variable (u : Index τ d) (p : CoeffRing τ d) :
    p.degreeOf u ≤ p.weightedTotalDegree (weight u.1) := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => le_trans ?_ (le_weightedTotalDegree _ hm)
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  have h := single_le_sum (f := fun a => m a • (weight u.1 a))
    (fun _ _ => Nat.zero_le _) (mem_univ u)
  have he : weight u.1 u = 1 := ite_eq_left rfl
  rw [he,smul_eq_mul,mul_one] at h
  exact h

theorem constant_of_weights (p : CoeffRing τ d) (h : ∀ i, p.weightedTotalDegree (weight i) = 0) :
    p = C (p.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  exact eq_empty_of_forall_notMem fun u hu =>
    mem_vars_iff_degreeOf_ne_zero.mp hu (Nat.eq_zero_of_le_zero ((degree_variable u p).trans_eq (h _)))

theorem integer_content (a : ℤ)
    (ha : ∀ e : Rows τ d ↪ Cols τ d, C a ∣ fullMinor e) : IsUnit a := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hn
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let t := params ι β K
  have hz : (a : K) = 0 :=
    (CharP.intCast_eq_zero_iff K p a).mpr (Int.natCast_dvd.mpr hpa)
  obtain ⟨e,he,_⟩ := minimal_minor (τ := τ) (d := d) t none
  obtain ⟨q,hq⟩ := ha e
  apply he
  rw [hq,map_mul,spec,eval₂Hom_C]
  simp [hz]

theorem sign_of_common (hd : ∀ i j, 0 < d i j) (h : Meets τ d)
    {p : CoeffRing τ d} (h₁ : resultant τ d h ∣ p)
    (h₂ : ∀ e : Rows τ d ↪ Cols τ d, p ∣ fullMinor e) :
    p = resultant τ d h ∨ p = -resultant τ d h := by
  obtain ⟨e,he,_⟩ := minimal_minor (τ := τ) (d := d) (params ι β ℚ) none
  have hn : p ≠ 0 := by
    intro hp
    have hz := h₂ e
    rw [hp,zero_dvd_iff] at hz
    exact he ((congrArg _ hz).trans (map_zero _))
  obtain ⟨q,rfl⟩ := h₁
  have hc := constant_of_weights q (fun i => by
    have hb := common_degree_bound i _ h₂
    rw [weighted_mul _ hn] at hb
    have hl := degree_lower hd h i
    omega)
  have hu := integer_content (τ := τ) (d := d) (q.coeff 0) (fun e => by
    rw [← hc]; exact dvd_trans (dvd_mul_left _ _) (h₂ e))
  rw [hc]
  rcases Int.isUnit_iff.mp hu with hq|hq <;> simp [hq]

local instance normalizeRing (τ : ι → β) (d : Option ι → β → ℕ) :
    NormalizedGCDMonoid (CoeffRing τ d) :=
  letI : StrongNormalizationMonoid (CoeffRing τ d) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  UniqueFactorizationMonoid.toNormalizedGCDMonoid _

def minorGcd (τ : ι → β) (d : Option ι → β → ℕ) : CoeffRing τ d :=
  (univ : Finset (Rows τ d ↪ Cols τ d)).gcd fullMinor

theorem dvd_minorGcd (q : CoeffRing τ d) :
    q ∣ minorGcd τ d ↔ ∀ e : Rows τ d ↪ Cols τ d, q ∣ fullMinor e := by
  simp only [minorGcd,Finset.dvd_gcd_iff,mem_univ,forall_const]

theorem gcd_sign (hd : ∀ i j, 0 < d i j) (h : Meets τ d) :
    minorGcd τ d = resultant τ d h ∨ minorGcd τ d = -resultant τ d h :=
  sign_of_common hd h ((dvd_minorGcd _).mpr (resultant_dvd_minor hd h))
    ((dvd_minorGcd _).mp dvd_rfl)

/-- All equations are universal, and the gcd is taken before any specialization. -/
theorem multiprojective_macaulay_gcd (hd : ∀ i j, 0 < d i j) (q : CoeffRing τ d) :
    q ∣ resultant τ d (meets_of_pos fun i j => hd (some i) j) ↔
      ∀ e : Rows τ d ↪ Cols τ d,
        q ∣ ((macaulay (X : Index τ d → CoeffRing τ d)).submatrix id e).det := by
  change _ ↔ ∀ e : Rows τ d ↪ Cols τ d, q ∣ fullMinor e
  rw [← dvd_minorGcd]
  rcases gcd_sign hd (τ := τ) (meets_of_pos fun i j => hd (some i) j) with h|h <;> simp [h]

end AlgebraicLifting.MultiResV8
