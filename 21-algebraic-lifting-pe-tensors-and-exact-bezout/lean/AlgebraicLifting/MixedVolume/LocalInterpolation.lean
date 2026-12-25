import AlgebraicLifting.MixedVolume.LocalPoint

/-! # Polynomial representatives in a product of local intersection rings -/
noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial

variable {K ι S : Type} [Field K]

abbrev localIntersection (f : ι → MvPolynomial ι K) (x : ι → K) :=
  pointRing x ⧸ equationIdeal f x

/-- Length over the residue field at a rational zero. -/
def multiplicity (f : ι → MvPolynomial ι K) (x : ι → K) : ℕ :=
  Module.finrank K (localIntersection f x)

def localReduction (f : ι → MvPolynomial ι K) (x : ι → K) :
    MvPolynomial ι K →ₐ[K] localIntersection f x :=
  (Ideal.Quotient.mkₐ K (equationIdeal f x)).comp (IsScalarTower.toAlgHom K _ _)

theorem localReduction_zero (f : ι → MvPolynomial ι K) (x : ι → K) (p : MvPolynomial ι K) :
    localReduction f x p = 0 ↔ algebraMap _ (pointRing x) p ∈ equationIdeal f x :=
  Ideal.Quotient.eq_zero_iff_mem

theorem IsIsolatedZero.kernel_radical {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) : (RingHom.ker (localReduction f x)).radical = pointIdeal x := by
  have hh : RingHom.ker (localReduction f x) =
      Ideal.comap (algebraMap _ (pointRing x)) (equationIdeal f x) :=
    Ideal.ext fun _ => localReduction_zero _ _ _
  rw [hh,← Ideal.comap_radical,h.radical]
  exact IsLocalization.AtPrime.under_maximalIdeal _ _

theorem point_maximal (x : ι → K) : (pointIdeal x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c,eval_C _⟩

theorem point_injective : Function.Injective (pointIdeal (ι := ι) (K := K)) := by
  intro x y hxy
  funext i
  have hx : X i - C (x i) ∈ pointIdeal x := by simp [pointIdeal,RingHom.mem_ker]
  rw [hxy] at hx
  simpa [pointIdeal,RingHom.mem_ker,sub_eq_zero,eq_comm] using hx

/-- Denominators outside the maximal ideal already have polynomial inverses
modulo the contraction of the local equation ideal. -/
theorem IsIsolatedZero.reduction_surjective {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) : Function.Surjective (localReduction f x) := by
  intro q
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (pointIdeal x).primeCompl p
  let J := RingHom.ker (localReduction f x)
  have hcop : J ⊔ Ideal.span {b.val} = ⊤ := by
    by_contra hbad
    obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hbad
    have hj : pointIdeal x ≤ M := by
      rw [← h.kernel_radical]
      exact (Ideal.radical_mono (le_sup_left.trans hle)).trans hM.isPrime.radical.le
    have heq := (point_maximal x).eq_of_le hM.ne_top hj
    exact b.property (heq.ge (hle (Submodule.mem_sup_right (Ideal.subset_span rfl))))
  obtain ⟨u,hu,v,hv,hh⟩ := Submodule.mem_sup.mp
    (show (1 : MvPolynomial ι K) ∈ J ⊔ Ideal.span {b.val} by rw [hcop]; exact Submodule.mem_top)
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hbc : localReduction f x b.val * localReduction f x c = 1 := by
    have hz : localReduction f x u = 0 := hu
    simpa only [map_add,hz,zero_add,map_mul,map_one] using congrArg (localReduction f x) hh
  have he' : Ideal.Quotient.mk (equationIdeal f x) p * localReduction f x b.val =
      localReduction f x a := by
    simp only [localReduction,AlgHom.comp_apply,IsScalarTower.coe_toAlgHom',
      Ideal.Quotient.mkₐ_eq_mk]
    rw [← map_mul,he]
  exact ⟨a*c,by rw [map_mul,← he',mul_assoc,hbc,mul_one]⟩

variable [Fintype ι]

theorem IsIsolatedZero.finite {f : ι → MvPolynomial ι K} {x : ι → K}
    (h : IsIsolatedZero f x) : Module.Finite K (localIntersection f x) := by
  let J := RingHom.ker (localReduction f x)
  have hle : J ≤ pointIdeal x := Ideal.le_radical.trans h.kernel_radical.le
  let ψ : MvPolynomial ι K ⧸ J →ₐ[K] K := Ideal.Quotient.liftₐ J (aeval x)
    (fun p hp => by rw [aeval_eq_eval]; exact hle hp)
  have hs : Function.Surjective ψ := fun c =>
    ⟨Ideal.Quotient.mk J (C c), by change aeval x (C c) = c; simp⟩
  have hn : RingHom.ker ψ ≤ nilradical _ := by
    intro z hz
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hp : p ∈ pointIdeal x := by
      change aeval x p = 0 at hz
      rw [aeval_eq_eval] at hz
      exact hz
    rw [← h.kernel_radical] at hp
    obtain ⟨n,hp⟩ := hp
    exact show IsNilpotent (Ideal.Quotient.mk J p) from
      ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp⟩
  have _ := Module.finite_of_surjective_of_ker_le_nilradical ψ hs hn
    (RingHom.ker ψ).fg_of_isNoetherianRing
  exact Module.Finite.equiv (Ideal.quotientKerAlgEquivOfSurjective
    h.reduction_surjective).toLinearEquiv

variable [Fintype S]

omit [Fintype ι] in
theorem localInterpolation (f : ι → MvPolynomial ι K)
    (x : S → ι → K) (hx : Function.Injective x) (h : ∀ s, IsIsolatedZero f (x s))
    (v : (s : S) → localIntersection f (x s)) :
    ∃ p : MvPolynomial ι K, ∀ s, localReduction f (x s) p = v s := by
  let J := fun s => RingHom.ker (localReduction f (x s))
  have hc : Pairwise (Function.onFun IsCoprime J) := by
    intro s t hst
    change IsCoprime (J s) (J t)
    rw [Ideal.isCoprime_iff_sup_eq,← Ideal.radical_eq_top,Ideal.radical_sup]
    unfold J
    rw [(h s).kernel_radical,(h t).kernel_radical,Ideal.radical_eq_top]
    have := point_maximal (x s)
    have := point_maximal (x t)
    exact Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_of_isMaximal
      (fun he => hst (hx (point_injective he))))
  choose q hq using fun s => (h s).reduction_surjective (v s)
  obtain ⟨p,hp⟩ := Ideal.exists_forall_sub_mem_ideal hc q
  refine ⟨p, fun s => ?_⟩
  have hh : localReduction f (x s) (p - q s) = 0 := hp s
  rwa [map_sub,sub_eq_zero,hq] at hh

omit [Fintype ι] in
theorem basis_of_joint_surjection (V : S → Type)
    [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)] [∀ s, Module.Finite K (V s)]
    (φ : (s : S) → MvPolynomial ι K →ₗ[K] V s)
    (hs : ∀ v : (s : S) → V s, ∃ p, ∀ s, φ s p = v s) :
    ∃ p : Fin (∑ s, Module.finrank K (V s)) → MvPolynomial ι K,
      ∀ c : Fin (∑ s, Module.finrank K (V s)) → K,
        (∀ s, φ s (∑ b, c b • p b) = 0) → ∀ b, c b = 0 := by
  rw [← Module.finrank_pi_fintype K]
  let B := Module.finBasis K ((s : S) → V s)
  choose p hp using fun b => hs (B b)
  refine ⟨p,?_⟩
  intro c hc
  apply Fintype.linearIndependent_iff.mp B.linearIndependent c
  funext s
  have hh := hc s
  simp only [map_sum,map_smul,hp] at hh
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hh

theorem localInterpolation_basis (f : ι → MvPolynomial ι K)
    (x : S → ι → K) (hx : Function.Injective x) (h : ∀ s, IsIsolatedZero f (x s)) :
    ∃ p : Fin (∑ s, multiplicity f (x s)) → MvPolynomial ι K,
      ∀ c : Fin (∑ s, multiplicity f (x s)) → K,
        (∀ s, algebraMap _ (pointRing (x s)) (∑ b, c b • p b) ∈ equationIdeal f (x s)) →
        ∀ b, c b = 0 := by
  have _ : ∀ s, Module.Finite K (localIntersection f (x s)) := fun s => (h s).finite
  obtain ⟨p,hp⟩ := basis_of_joint_surjection (fun s => localIntersection f (x s))
    (fun s => (localReduction f (x s)).toLinearMap) (localInterpolation f x hx h)
  exact ⟨p,fun c hc => hp c (fun s => (localReduction_zero _ _ _).mpr (hc s))⟩

end AlgebraicLifting.MixedVolume
