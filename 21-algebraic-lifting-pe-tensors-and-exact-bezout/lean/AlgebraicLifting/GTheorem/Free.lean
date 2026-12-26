import AlgebraicLifting.GTheorem.Straighten

/-! Independence before reduction follows from a triangular family of restrictions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]
variable {F N : T → Finset σ} {q : T → ℝ} {μ : ι → Poly σ K}
variable [Fintype T]

theorem comb_add (N : T → Finset σ) (μ : ι → Poly σ K) (a b : T → Poly ι K) :
    comb N μ (a+b) = comb N μ a + comb N μ b := by
  simp only [comb,Pi.add_apply,map_add,mul_add,sum_add_distrib]

theorem comb_sub (N : T → Finset σ) (μ : ι → Poly σ K) (a b : T → Poly ι K) :
    comb N μ (a-b) = comb N μ a - comb N μ b := by
  simp only [comb,Pi.sub_apply,map_sub,mul_sub,sum_sub_distrib]

variable [Fintype σ] [Fintype ι]

theorem vanish_comb (S : Shell F N q) (hs : Parameters F μ)
    {c : T → Poly ι K} (h : comb N μ c ∈ van F) : ∀ t, c t = 0 := by
  intro z
  by_contra hz
  obtain ⟨t,ht,hm⟩ := exists_max_image (univ.filter fun t => c t ≠ 0) q
    ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have e := van_iff.mp h t
  rw [comb,map_sum,sum_eq_single_of_mem t (mem_univ _)] at e
  · rw [map_mul,word_cut,val_toFinset,ite_eq_left (S.sub t)] at e
    exact (mem_filter.mp ht).2 (hs.independent _ _ ((mul_eq_zero.mp e).resolve_left (word_ne _)))
  intro u hu hne
  rw [map_mul,word_cut,val_toFinset]
  split
  next hsub =>
    have hc : c u = 0 := by
      by_contra h'
      exact (hm u (mem_filter.mpr ⟨hu,h'⟩)).not_gt (S.down u t hsub hne.symm)
    rw [hc,map_zero,map_zero,mul_zero]
  exact zero_mul _

theorem expand_free (S : Shell F N q) (hs : Parameters F μ) (p : Poly σ K) :
    ∃ c, ∀ u, cut (F u) p = cut (F u) (comb N μ c) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨b,hb⟩ := hr
    exact ⟨c+b,fun t => by rw [comb_add,map_add,map_add,hc,hb]⟩
  | monomial m a =>
    have ex : ∃ (b : K) (w : Multiset σ), monomial m a = b • word w := by
      refine MvPolynomial.induction_on_monomial ?_ ?_ m a
      · exact fun r => ⟨r,0,by simp [word,smul_eq_C_mul]⟩
      rintro p i ⟨b,w,rfl⟩
      exact ⟨b,i ::ₘ w,by rw [word_cons,mul_comm (X i),smul_mul_assoc]⟩
    obtain ⟨b,w,hw⟩ := ex
    rw [hw]
    obtain ⟨c,_,hc⟩ := (layer _ _ _ _).smul_mem b (straighten S hs w.card w rfl)
    exact ⟨c,hc⟩


theorem comb_reduced (S : Shell F N q) (hs : Parameters F μ)
    {c : T → Poly ι K} (h : comb N μ c ∈ red F μ) (t : T) :
    constantCoeff (c t) = 0 := by
  obtain ⟨p,hp,b,e⟩ := reduce_iff.mp h
  choose v hv using fun i => expand_free S hs (b i)
  let a (t : T) : Poly ι K := ∑ i, X i * v i t
  have ea : comb N μ a = ∑ i, μ i * comb N μ (v i) := by
    simp only [a,comb,map_sum,map_mul,bind₁_X_right,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hz : comb N μ (c-a) ∈ van F := by
    rw [comb_sub,ea,← e]
    apply van_iff.mpr
    intro u
    simp only [map_sub,map_add,van_iff.mp hp,zero_add,map_sum,map_mul,hv,sub_self]
  have he := vanish_comb S hs hz t
  rw [Pi.sub_apply,sub_eq_zero] at he
  simp [he,a]

theorem tile_ne (S : Shell F N q) (hs : Parameters F μ) (t : T) :
    word (N t).val ∉ red F μ := by
  intro h
  let c (u : T) : Poly ι K := if u = t then 1 else 0
  have he : comb N μ c = word (N t).val := by simp [comb,c,apply_ite]
  have hh := comb_reduced S hs (he.symm ▸ h : comb N μ c ∈ red F μ) t
  simp [c] at hh

end AlgebraicLifting.GTheorem
