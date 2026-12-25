import AlgebraicLifting.Intersection.GradedTransport
import AlgebraicLifting.Intersection.TorusSaturation

/-! # The high-degree kernel of localization at the torus zeros -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume Finset Module

variable {ι K : Type} [Fintype ι] [Field K] [DecidableEq ι]
    {P : ι → MixedVolume.Poly ι} {f : ι → MvPolynomial ι K}

theorem fit_relation {n : Option ι →₀ ℕ} (hn : ∀ i, 0 < n (some i))
    {p : MvPolynomial ι K} (hp : p ∈ Ideal.span (Set.range f)) :
    ∃ m k : ℕ, (∏ i : ι, X i)^m * p ∈ J P f (n + extra ι k) := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  obtain ⟨m,k,hk⟩ := fit_coefficients P (fun i => n - step (some i)) q
  refine ⟨m,k,?_⟩
  rw [mul_sum]
  apply Submodule.sum_mem
  intro i _
  have h := relation (wide P) some f i (hk i)
  rw [add_right_comm, pred_step (hn i)] at h
  rwa [mul_comm (q i), mul_left_comm]

theorem saturated [IsAlgClosed K] (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : BernsteinCondition P f) :
    ∃ k : ℕ, ∃ a : ι →₀ ℕ, ∀ n ≥ a, ∀ p ∈ W P (K := K) (grade k n),
      (∀ x, TorusZero f x → localReduction f x p = 0) → p ∈ J P f (grade k n) := by
  obtain ⟨b,h1,hx⟩ := transport hs hc
  obtain ⟨a,ha⟩ := grade_le b
  refine ⟨b none,a,?_⟩
  intro n hn p hp hz
  obtain ⟨r,hr⟩ := torus_saturation f p hz
  obtain ⟨m,k,hk⟩ := fit_relation (P := P) (n := grade (b none) n)
    (fun i => by rw [grade_some]; exact (ha n hn).2 i) hr
  rw [← mul_assoc, ← pow_add] at hk
  exact cancel_transport hs h1 hx _ (ha n hn).1 hp _ _ hk

theorem kernel_dimension {S : Type} [Fintype S] (V : S → Type)
    [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)] [∀ s, Module.Finite K (V s)]
    (E : (s : S) → MvPolynomial ι K →ₗ[K] V s)
    (n : Option ι →₀ ℕ)
    (h : ∀ p ∈ W P (K := K) n, (∀ s, E s p = 0) → p ∈ J P f n)
    (hle : J P f n ≤ W P n) :
    finrank K (W P (K := K) n) - finrank K (J P f n) ≤ ∑ s, finrank K (V s) := by
  let L := LinearMap.pi E
  let _ := finite_piece (wide P) K n
  have he := rank_on (W P (K := K) n) L
  have hm : W P (K := K) n ⊓ LinearMap.ker L ≤ J P f n :=
    fun p hp => h p hp.1 (fun s => congrFun (LinearMap.mem_ker.mp hp.2) s)
  have _ : FiniteDimensional K (J P f n) := Submodule.finiteDimensional_of_le hle
  have ht := Submodule.finrank_mono hm
  have hv := Submodule.finrank_le ((W P (K := K) n).map L)
  rw [Module.finrank_pi_fintype] at hv
  exact tsub_le_iff_right.mpr (he.symm.trans_le (Nat.add_le_add hv ht))

theorem slice_dimension (Z : Finset (ι → K)) (hz : ∀ x, x ∈ Z ↔ TorusZero f x)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x)
    (n : Option ι →₀ ℕ)
    (h : ∀ p ∈ W P (K := K) n, (∀ x, TorusZero f x → localReduction f x p = 0) →
      p ∈ J P f n)
    (hle : J P f n ≤ W P n) :
    finrank K (W P (K := K) n) - finrank K (J P f n) ≤ ∑ x ∈ Z, multiplicity f x := by
  let _ : ∀ x : Z, Module.Finite K (localIntersection f x.val) := fun x => (hi _ x.property).finite
  rw [← sum_attach Z (multiplicity f)]
  refine kernel_dimension (fun x : Z => localIntersection f x.val)
    (fun x => (localReduction f x.val).toLinearMap) n ?_ hle
  exact fun p hp he => h p hp (fun x hx => he ⟨x, (hz x).mpr hx⟩)

end AlgebraicLifting.Intersection.Graded
