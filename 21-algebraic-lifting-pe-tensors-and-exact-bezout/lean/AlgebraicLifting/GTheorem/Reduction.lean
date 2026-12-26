import AlgebraicLifting.GTheorem.Cartier

/-! Artinian reduction by parameters and its Frobenius thickening. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

def van (F : T → Finset σ) : Ideal (Poly σ K) := ⨅ t, RingHom.ker (cut (K := K) (F t))

theorem van_iff {F : T → Finset σ} {p : Poly σ K} :
    p ∈ van F ↔ ∀ t, cut (F t) p = 0 := by
  simp only [van,Submodule.mem_iInf,RingHom.mem_ker]

def red (F : T → Finset σ) (μ : ι → Poly σ K) : Ideal (Poly σ K) :=
  van F ⊔ Ideal.span (Set.range μ)

theorem van_red (F : T → Finset σ) (μ : ι → Poly σ K) :
    van F ≤ red F μ := le_sup_left

theorem rel (F : T → Finset σ) (μ : ι → Poly σ K) (i : ι) : μ i ∈ red F μ :=
  (le_sup_right : Ideal.span (Set.range μ) ≤ red F μ)
    (Ideal.subset_span (Set.mem_range_self i))

variable [Fintype ι] {F : T → Finset σ} {μ : ι → Poly σ K} {p : Poly σ K}

theorem reduce_iff : p ∈ red F μ ↔ ∃ q : Poly σ K, q ∈ van F ∧
    ∃ b : ι → Poly σ K, q + ∑ i, μ i * b i = p := by
  simp only [red,Submodule.mem_sup,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨q,hq,_,⟨b,rfl⟩,rfl⟩
    exact ⟨q,hq,b,by simp only [mul_comm]⟩
  rintro ⟨q,hq,b,rfl⟩
  exact ⟨q,hq,_,⟨b,by simp only [mul_comm]⟩,rfl⟩

def thick (F : T → Finset σ) (μ : ι → Poly σ K) := red F (fun i => μ i ^ 2)

theorem to_thick (h : p ∈ red F μ) : (∏ i, μ i)*p ∈ thick F μ := by
  obtain ⟨q,hq,b,rfl⟩ := reduce_iff.mp h
  rw [mul_add,mul_sum]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (van_red _ _ hq)) (Ideal.sum_mem _ ?_)
  intro i hi
  rw [← mul_prod_erase _ _ hi,show μ i * _ * (μ i * b i) =
    (μ i)^2 * ((∏ j ∈ univ.erase i, μ j)*b i) by ring]
  exact Ideal.mul_mem_right _ _ (rel F (fun j => μ j ^ 2) i)

variable [CharP K 2]

theorem thick_d (D : Diff K) (h : p ∈ thick F μ) : coeffD D p ∈ thick F μ := by
  obtain ⟨q,hq,b,rfl⟩ := reduce_iff.mp h
  refine reduce_iff.mpr ⟨coeffD D q,van_iff.mpr (fun t => ?_),fun i => coeffD D (b i),?_⟩
  · rw [← coeffD_cut,van_iff.mp hq,map_zero]
  simp only [map_add,map_sum,coeffD_mul,coeffD_sq,zero_mul,zero_add]

theorem of_thick (h : p^2 ∈ thick F μ) : p ∈ red F μ := by
  obtain ⟨g,hs,hg⟩ := split_coeff K
  obtain ⟨q,hq,b,e⟩ := reduce_iff.mp h
  refine reduce_iff.mpr ⟨halve g q,van_iff.mpr (fun t => ?_),fun i => halve g (b i),?_⟩
  · rw [← halve_cut,van_iff.mp hq,map_zero]
  have h1 : halve g (1 : Poly σ K) = 1 := by
    simpa only [zero_add,one_pow,MvPolynomial.one_def] using
      (halve_even g (0 : σ →₀ ℕ) ((1 : K)^2)).trans (congrArg (monomial _) (hs 1))
  rw [← mul_one p,← h1,← halve_mul hg, mul_one,← e,map_add,map_sum]
  simp only [halve_mul hg]

end AlgebraicLifting.GTheorem
