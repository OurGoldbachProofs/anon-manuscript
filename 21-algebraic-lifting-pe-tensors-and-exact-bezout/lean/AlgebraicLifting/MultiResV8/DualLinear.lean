import AlgebraicLifting.MultiResV8.GridPoints

/-! An oversubscribed block kills the dual. A balanced assignment leaves at most one test. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β I K : Type} [Fintype ι] [Fintype β] [Fintype I] [DecidableEq β] [Field K]

def Supported (τ : ι → β) (m : β → ℕ) (μ : Module.Dual K (Poly τ K)) :=
  ∀ (p : Poly τ K) (j : β) (n : ℕ), IsWeightedHomogeneous (blockWeight (Sum.elim id τ) j)
    p n → n ≠ m j → μ p = 0

def Annihilates (τ : ι → β) (t : Params ι β K) (r : I ↪ Option ι)
    (S : I → Finset (Label β)) (μ : Module.Dual K (Poly τ K)) :=
  ∀ i (p : Poly τ K), μ (p * split τ t (r i) (S i)) = 0

def origin (τ : ι → β) (m : β → ℕ) : Poly τ K :=
  ∏ j, (X (.inl j)) ^ m j

variable {τ : ι → β} {t : Params ι β K} {r : I ↪ Option ι} {m : β → ℕ}
  {a : I → Label β} {μ : Module.Dual K (Poly τ K)}

omit [Fintype β] in
theorem annihilate_roots (h : Annihilates τ t r (fun i => {a i}) μ)
    (p : Poly τ K) (j : β) (v : K) (hv : v ∈ rootsIn t r a j) :
    Polynomial.eval v (readBlock τ j (fun u => μ (p * X u))) = 0 := by
  classical
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  rw [← (mem_filter.mp hi).2,← linear_dual]
  simpa only [split,prod_singleton,factor] using h i p

theorem excess_zero (hs : Supported τ m μ) (h : Annihilates τ t r (fun i => {a i}) μ)
    {j : β} (he : dimB τ j < blockPowers (fun i => (a i).1) j) (hm : 0 < m j) :
    μ = 0 := by
  have hn (p : Poly τ K) (u : β ⊕ ι) (hu : Sum.elim id τ u = j) : μ (p * X u) = 0 := by
    have hz := read_unique τ j _ _ (annihilate_roots h p j) (Or.inl (by rw [roots_card]; exact he))
    cases u with
    | inl b =>
      change b = j at hu
      subst b
      exact (read_top τ j _).symm.trans (by rw [hz,Polynomial.coeff_zero])
    | inr b =>
      exact (read_coeff τ j _ ⟨b,hu⟩).symm.trans (by rw [hz,Polynomial.coeff_zero])
  apply LinearMap.ext
  intro p
  change μ p = 0
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,add_zero]
  | monomial e c =>
    by_cases hg : Finsupp.weight (blockWeight (Sum.elim id τ) j) e = m j
    · rw [blockWeight_sum] at hg
      obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero (hg.trans_ne hm.ne')
      have hl : Finsupp.single u.val 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hu)
      have hz := hn (monomial (e - Finsupp.single u.val 1) c) u.val u.property
      rwa [X,monomial_mul_monomial,tsub_add_cancel_of_le hl,mul_one] at hz
    exact hs _ j _ (isWeightedHomogeneous_monomial _ _ _ rfl) hg

omit [Fintype β] in
theorem move_to_origin (h : Annihilates τ t r (fun i => {a i}) μ)
    (hb : blockPowers (fun i => (a i).1) = blockPowers τ)
    (p : Poly τ K) (u : β ⊕ ι) (hz : μ (p * X (.inl (Sum.elim id τ u))) = 0) :
    μ (p * X u) = 0 := by
  cases u with
  | inl b => exact hz
  | inr b =>
    have ht := read_unique τ (τ b) _ _ (annihilate_roots h p (τ b))
      (Or.inr ⟨by rw [roots_card,hb,blockPowers_apply],hz⟩)
    exact (read_coeff τ (τ b) _ ⟨b,rfl⟩).symm.trans (by rw [ht,Polynomial.coeff_zero])

omit [Fintype ι] in
theorem origin_hom (τ : ι → β) (z : β → ℕ) :
    BlockHomogeneous (Sum.elim id τ) z (origin τ z : Poly τ K) := by
  intro j
  let w := blockWeight (Sum.elim id τ) j
  have he : ∑ k : β, z k • w (.inl k) = z j := by
    rw [Fintype.sum_eq_single j]
    · simp [w,blockWeight]
    intro k hk
    simp [w,blockWeight,hk]
  have hh := IsWeightedHomogeneous.prod univ
    (fun k : β => (X (.inl k) : Poly τ K) ^ z k) (fun k => z k • w (.inl k))
      (fun k _ => (isWeightedHomogeneous_X K w _).pow _)
  rw [he] at hh
  exact hh

omit [Fintype ι] in
theorem origin_more (τ : ι → β) (z : β → ℕ) (j : β) :
    (origin τ z : Poly τ K) * X (.inl j) = origin τ (z + Pi.single j 1) := by
  simp only [origin,Pi.add_apply,pow_add,prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single j]
  · simp
  intro k hk
  simp [Pi.single_eq_of_ne hk]

theorem balanced_zero (hs : Supported τ m μ) (h : Annihilates τ t r (fun i => {a i}) μ)
    (hb : blockPowers (fun i => (a i).1) = blockPowers τ) (ho : μ (origin τ m) = 0) :
    μ = 0 := by
  have hz (p : Poly τ K) (z : β → ℕ) : μ (p * origin τ z) = 0 := by
    induction p using MvPolynomial.induction_on generalizing z with
    | C c =>
      have hk : μ (origin τ z) = 0 := by
        by_cases he : z = m
        · rw [he,ho]
        obtain ⟨j,hj⟩ := Function.ne_iff.mp he
        exact hs _ j _ (origin_hom τ z j) hj
      rw [← smul_eq_C_mul,map_smul,hk,smul_zero]
    | add p q hp hq => rw [add_mul,map_add,hp,hq,add_zero]
    | mul_X p u hp =>
      rw [mul_right_comm]
      apply move_to_origin h hb
      rw [mul_assoc,origin_more,hp]
  exact LinearMap.ext fun p => by simpa [origin] using hz p 0

end AlgebraicLifting.MultiResV8
