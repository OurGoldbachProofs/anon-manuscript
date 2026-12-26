import AlgebraicLifting.GTheorem.Duality

/-! Generic strong Lefschetz in characteristic two for shells admitting reverse shellings and top tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

open Module

variable {F N : T → Finset σ} {q : T → ℝ} {k : ℕ}
variable [Fintype T] [Fintype σ] [Fintype ι]

abbrev params (a : Option ι → σ → K) (i : ι) := form (a (some i))

abbrev ell (F : T → Finset σ) (a : Option ι → σ → K) :=
  proj F (params a) (form (a none))

variable {a : Option ι → σ → K}

theorem power_grade (S : Shell F N q) (hs : Parameters F (params a))
    {x : RingQ F (params a)} (hx : x ∈ grade F N (params a) k) (r : ℕ) :
    ell F a ^ r * x ∈ grade F N (params a) (k+r) := by
  induction r with
  | zero => rwa [pow_zero,one_mul]
  | succ r ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact multiply_form S hs _ ih

variable [CharP K 2]

theorem generic_kernel (S : Shell F N q) (hF : ∀ t, (F t).card = Fintype.card ι)
    (hs : Parameters F (params a)) (ht : Top F (params a))
    (ha : IndependentRows (fun i => form (a i)))
    {x : RingQ F (params a)} (hx : x ∈ grade F N (params a) k)
    (r : ℕ) (hr : 2*k+r ≤ Fintype.card ι) (h : ell F a ^ r * x = 0) : x = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases he : r = 0
    · rwa [he,pow_zero,one_mul] at h
    apply ih (r/2) (by omega) (by omega)
    refine perfect S ht (power_grade S hs hx _) ?_
    intro t
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective x
    change proj F (params a) p = x at hp
    rw [← hp,ell,← map_pow,← map_mul] at h
    rw [← hp,ell,← map_pow,← map_mul,← map_mul,proj_zero]
    refine descend ha (p := p) (r := r) ?_ _ ?_
    · rw [sq p,← mul_assoc]
      exact Ideal.mul_mem_right _ _ (proj_zero.mp h)
    rw [card_val,card_sdiff_of_subset (S.sub _),hF,t.property]
    omega


/-- Anisotropy in every degree through the middle. -/
theorem anisotropy (S : Shell F N q) (hF : ∀ t, (F t).card = Fintype.card ι)
    (hs : Parameters F (params a)) (ht : Top F (params a))
    (ha : IndependentRows (fun i => form (a i)))
    {x : RingQ F (params a)} (hx : x ∈ grade F N (params a) k)
    (r : ℕ) (hr : 2*k+r ≤ Fintype.card ι) (h : ell F a ^ r * x^2 = 0) : x = 0 := by
  apply generic_kernel S hF hs ht ha hx (r/2) (by omega)
  refine perfect S ht (power_grade S hs hx _) ?_
  intro t
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective x
  change proj F (params a) p = x at hp
  rw [← hp,ell,← map_pow,← map_pow,← map_mul] at h
  rw [← hp,ell,← map_pow,← map_mul,← map_mul,proj_zero]
  refine descend ha (p := p) (r := r) (proj_zero.mp h) _ ?_
  rw [card_val,card_sdiff_of_subset (S.sub _),hF,t.property]
  omega

def powerMap (S : Shell F N q) (hs : Parameters F (params a)) (k r : ℕ) :
    grade F N (params a) k →ₗ[K] grade F N (params a) (k+r) :=
  (LinearMap.mulLeft K (ell F a ^ r)).restrict (fun _ hx => power_grade S hs hx r)

theorem generic_lefschetz (S : Shell F N q) (hF : ∀ t, (F t).card = Fintype.card ι)
    (hs : Parameters F (params a)) (ht : Top F (params a))
    (ha : IndependentRows (fun i => form (a i)))
    (k r : ℕ) (hr : 2*k+r ≤ Fintype.card ι) :
    Function.Injective (powerMap S hs k r) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (generic_kernel S hF hs ht ha x.property r hr (congrArg Subtype.val hx))

theorem quotient_dimension (S : Shell F N q) (hF : ∀ t, (F t).card = Fintype.card ι)
    (hs : Parameters F (params a)) (ht : Top F (params a))
    (ha : IndependentRows (fun i => form (a i)))
    (k : ℕ) (hk : 2*k+1 ≤ Fintype.card ι) :
    Fintype.card (Step N (k+1)) = Fintype.card (Step N k) +
      finrank K (grade F N (params a) (k+1) ⧸ LinearMap.range (powerMap S hs k 1)) := by
  let _ : Module.Finite K (grade F N (params a) k) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  let _ : Module.Finite K (grade F N (params a) (k+1)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have h₁ := (powerMap S hs k 1).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (generic_lefschetz S hF hs ht ha k 1 hk),finrank_bot,
    add_zero] at h₁
  rw [← finrank_span_eq_card (shell_independent S ht (k+1)),
    ← finrank_span_eq_card (shell_independent S ht k)]
  have h₂ := Submodule.finrank_quotient_add_finrank (LinearMap.range (powerMap S hs k 1))
  rw [h₁,add_comm] at h₂
  exact h₂.symm

end AlgebraicLifting.GTheorem
