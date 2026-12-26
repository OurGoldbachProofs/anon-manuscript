import AlgebraicLifting.GTheorem.Shell

/-! Straightening with parameters while retaining the constant terms of the expansion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]
variable [Fintype σ] [Fintype ι]

structure Parameters (F : T → Finset σ) (μ : ι → Poly σ K) : Prop where
  solve : ∀ t i, i ∈ F t → ∃ (a : ι → K) (b : σ → K),
    b i = 1 ∧ (∀ j ∈ F t, j ≠ i → b j = 0) ∧
    ∑ k, C (a k) * μ k = ∑ j, C (b j) * X j
  independent : ∀ t p, cut (F t) (bind₁ μ p) = 0 → p = 0

variable {F N : T → Finset σ} {q : T → ℝ} {μ : ι → Poly σ K}
variable [Fintype T]

theorem escape (hs : Parameters F μ) (t : T) {i : σ} (hi : i ∈ F t)
    {w : Multiset σ} {k : ℕ} (hw : word w ∈ layer F N μ w.card)
    (bad : word (i ::ₘ w) ∉ layer F N μ k) :
    ∃ j ∉ F t, word (j ::ₘ w) ∉ layer F N μ k := by
  obtain ⟨a,b,hb,hz,e⟩ := hs.solve _ _ hi
  let V := layer F N μ k
  let f (j : σ) := C (b j) * X j * word (K := K) w
  have ok : ∑ j, f j ∈ V := by
    unfold f
    rw [← sum_mul,← e,sum_mul]
    refine V.sum_mem fun j _ => ?_
    rw [mul_assoc,← smul_eq_C_mul]
    exact V.smul_mem _ (layer_param _ _ _ hw _ _)
  by_contra! h
  have om : ∑ j ∈ univ.erase i, f j ∈ V := by
    refine V.sum_mem fun j hj => ?_
    unfold f
    by_cases ha : j ∈ F t
    · rw [hz _ ha (mem_erase.mp hj).1,map_zero,zero_mul,zero_mul]
      exact V.zero_mem
    rw [mul_assoc,← smul_eq_C_mul,← word_cons]
    exact V.smul_mem _ (h j ha)
  have hh := V.sub_mem ok om
  rw [sum_erase_eq_sub (mem_univ i),sub_sub_cancel] at hh
  unfold f at hh
  rw [hb,map_one,one_mul,← word_cons] at hh
  exact bad hh

theorem straighten (S : Shell F N q) (hs : Parameters F μ) (k : ℕ) (v : Multiset σ)
    (hv : v.card = k) : word v ∈ layer F N μ k := by
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    let Bad (t : T) := ∃ w : Multiset σ, w.card = k ∧ word w ∉ layer F N μ k ∧
      N t ⊆ w.toFinset ∧ w.toFinset ⊆ F t
    have find (w : Multiset σ) (h : word w ∉ layer F N μ k) :
        ∃ t, N t ⊆ w.toFinset ∧ w.toFinset ⊆ F t := by
      apply S.cover
      exact Classical.byContradiction fun hc => h (layer_van _ _ _ _ (word_out hc))
    by_contra h
    obtain ⟨z,hz⟩ := find v h
    obtain ⟨t,ht,hmin⟩ := exists_min_image (univ.filter Bad) q
      ⟨z,mem_filter.mpr ⟨mem_univ _,v,hv,h,hz⟩⟩
    obtain ⟨_,w,hk,hb,hn,hf⟩ := mem_filter.mp ht
    have hw : (N t).val ≤ w :=
      (Multiset.le_iff_subset (N t).nodup).mpr fun _ hu => Multiset.mem_toFinset.mp (hn hu)
    obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp hw
    have hu : u ≠ 0 := by
      intro h₀
      rw [h₀,add_zero,card_val] at hk
      rw [h₀,add_zero,← hk] at hb
      exact hb (layer_self _ _ _ t)
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hu
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.add_cons] at hk hb hf
    let b := (N t).val + u
    have hi' : i ∈ F t := hf (by simp)
    have hlt : b.card < k := by rw [← hk,Multiset.card_cons]; exact Nat.lt_succ_self _
    obtain ⟨j,hj,hbad⟩ := escape hs t hi' (ih _ hlt b rfl) hb
    obtain ⟨y,hy,hy'⟩ := find _ hbad
    have hjy : j ∈ F y := hy' (by simp)
    have hyt : y ≠ t := fun he => hj (he ▸ hjy)
    have hny : N t ⊆ F y := fun a ha => hy' (by simp [b,ha])
    exact (hmin y (mem_filter.mpr ⟨mem_univ _,j ::ₘ b,(by rw [Multiset.card_cons] at hk ⊢; exact hk),hbad,hy,hy'⟩)).not_gt (S.down _ _ hny hyt)

end AlgebraicLifting.GTheorem
