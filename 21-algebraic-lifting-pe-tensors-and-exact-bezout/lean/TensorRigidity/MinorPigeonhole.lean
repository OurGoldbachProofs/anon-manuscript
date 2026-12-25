import TensorRigidity.MinorExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open scoped Pointwise
variable {A : Type*} [CommRing A] {ι σ : Type*} {k m : ℕ}

/-- Each unordered tail set is charged only once. -/
theorem columns_inj (X : Matrix ι σ A) (u : σ) {P : Fin (k + 1) → ι} {J : Fin k → σ}
    (h : v X P J u ≠ 0) : Function.Injective (Fin.cons u J : Fin (k + 1) → σ) := by
  intro i j hij
  by_contra hn
  apply h
  exact det_zero_of_column_eq hn (fun t => congrArg (X (P t)) hij)

theorem color_mem [Fintype σ] [DecidableEq σ] (X : Matrix ι σ A) (u : σ)
    {P : Fin (k + 1) → ι} {J : Fin k → σ} (h : v X P J u ≠ 0) :
    univ.image J ∈ (univ.erase u).powersetCard k := by
  have hi := columns_inj X u h
  have hJ : Function.Injective J := by
    intro i j hij
    apply Fin.succ_inj.mp
    apply hi
    simpa using hij
  rw [mem_powersetCard, card_image_of_injective _ hJ, card_univ, Fintype.card_fin]
  refine ⟨?_, rfl⟩
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  refine mem_erase.mpr ⟨?_, mem_univ _⟩
  intro he
  exact Fin.succ_ne_zero i (hi (by simpa using he))

theorem order_bijection {n : ℕ} (C D : Fin n → σ) (hc : Function.Injective C)
    (hd : Function.Injective D) (hr : Set.range C = Set.range D) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, D (e i) = C i := by
  let iso : Set.range C ≃ Set.range D :=
    Equiv.subtypeEquivProp (show (fun x => x ∈ Set.range C) = (fun x => x ∈ Set.range D)
      by rw [hr])
  let ec := Equiv.ofInjective C hc
  let ed := Equiv.ofInjective D hd
  refine ⟨(ec.trans iso).trans ed.symm, fun i => ?_⟩
  exact congrArg Subtype.val (ed.apply_symm_apply (iso (ec i)))

theorem reorder [DecidableEq σ] (X : Matrix ι σ A) (u : σ)
    {P Q : Fin (k + 1) → ι} {J L : Fin k → σ}
    (hp : v X P J u ≠ 0) (hq : v X Q L u ≠ 0)
    (hr : univ.image J = univ.image L) :
    ∃ c : A, v X P J u = c * v X P L u := by
  have he := congrArg (fun t : Finset σ => (t : Set σ)) hr
  simp only [coe_image, coe_univ, Set.image_univ] at he
  obtain ⟨e, h⟩ := order_bijection _ _ (columns_inj X u hp) (columns_inj X u hq)
    (by rw [Fin.range_cons, Fin.range_cons, he])
  let M := X.submatrix P (Fin.cons u L : Fin (k + 1) → σ)
  have hm : M.submatrix id e = X.submatrix P (Fin.cons u J : Fin (k + 1) → σ) := by
    ext i j
    exact congrArg (X (P i)) (h j)
  exact ⟨_, hm ▸ det_permute' e M⟩

theorem product_pigeonhole {β : Type*} [DecidableEq β] {n : ℕ}
    (C : Finset β) (color : Fin n → β) (hc : ∀ i, color i ∈ C)
    (hn : C.card * m < n) (f : Fin n → A) (I : Ideal A)
    (hp : ∀ s : Fin (m + 1) → Fin n, (∀ i, color (s i) = color (s 0)) →
       ∏ i, f (s i) ∈ I) :
    ∏ i, f i ∈ I := by
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (fun i _ => hc i) (by simpa using hn : C.card * m < #(univ : Finset (Fin n)))
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hb
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans htc)).symm
  have he : ∀ i, color (e i) = b := fun i => (mem_filter.mp (ht (e i).property)).2
  have hm := hp (fun i => e i) (fun i => (he i).trans (he 0).symm)
  rw [← prod_sdiff (subset_univ t)]
  apply Ideal.mul_mem_left
  rw [prod_subtype t (p := fun i => i ∈ t) (fun _ => Iff.rfl), ← Equiv.prod_comp e]
  exact hm

theorem powers_of_minors [Fintype σ] (X : Matrix ι σ A) (u : σ) (I : Ideal A)
    (h : ∀ (J : Fin k → σ) (S : Fin (m + 1) → Fin (k + 1) → ι),
      ∏ i, v X (S i) J u ∈ I) :
    minors X u k ^ (1 + m * (Fintype.card σ - 1).choose k) ≤ I := by
  classical
  let n := 1 + m * (Fintype.card σ - 1).choose k
  rw [minors, Ideal.span, Submodule.span_pow]
  apply Ideal.span_le.mpr
  intro a ha
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp ha
  change ∀ i : Fin n, ∃ (P : Fin (k + 1) → ι) (J : Fin k → σ), v X P J u = f i at hf
  choose P J he using hf
  by_cases hz : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [prod_eq_zero (mem_univ i) hi]
    exact I.zero_mem
  have hn : ∀ i, v X (P i) (J i) u ≠ 0 := by
    intro i
    rw [he]
    exact fun hi => hz ⟨i, hi⟩
  apply product_pigeonhole (m := m) ((univ.erase u).powersetCard k)
    (fun i => univ.image (J i)) (fun i => color_mem X u (hn i))
  · rw [card_powersetCard, card_erase_of_mem (mem_univ u), card_univ, mul_comm]
    omega
  intro s hs
  choose c hc using fun i => reorder X u (hn (s i)) (hn (s 0)) (hs i)
  have hprod : ∏ i, f (s i) = (∏ i, c i) * ∏ i, v X (P (s i)) (J (s 0)) u := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => (he _).symm.trans (hc i))
  rw [hprod]
  exact Ideal.mul_mem_left I _ (h _ (fun i => P (s i)))

end TensorRigidity.Minor
