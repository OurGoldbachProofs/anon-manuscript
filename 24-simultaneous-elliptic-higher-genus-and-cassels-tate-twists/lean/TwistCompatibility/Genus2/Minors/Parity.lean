import TwistCompatibility.Genus2.Minors.Minimum

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix
variable {ι κ K : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem fixedPoint {σ : Equiv.Perm ι} (h : σ⁻¹ = σ)
    (ho : ¬ 2 ∣ Fintype.card ι) : ∃ x, σ x = x := by
  by_contra! he
  apply ho
  rw [← ZMod.natCast_eq_zero_iff]
  have hh : (∑ _ : ι, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun x _ => σ x) (fun _ _ => CharTwo.add_self_eq_zero _)
      (fun x _ _ => he x) (fun _ _ => Finset.mem_univ _) (fun x _ => by
        exact (congrArg (fun s : Equiv.Perm ι => s (σ x)) h.symm).trans
          (σ.symm_apply_apply x))
  simpa using hh

variable [CharP K 2]

theorem even_order (A : Matrix ι ι K) (ha : Aᵀ = A) (hd : ∀ i, A i i = 0) (hn : A.det ≠ 0) :
    2 ∣ Fintype.card ι := by
  by_contra ho
  apply hn
  rw [det_apply']
  refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun σ _ => inv_inv σ)
  · intro σ _
    have hs : (∏ i, A (σ⁻¹ i) i) = ∏ i, A (σ i) i := by
      rw [← Equiv.prod_comp σ (fun i => A (σ⁻¹ i) i)]
      refine Finset.prod_congr rfl fun i _ => ?_
      change A (σ.symm (σ i)) (σ i) = _
      rw [σ.symm_apply_apply]
      exact congrArg (fun M => M (σ i) i) ha
    rw [hs, Equiv.Perm.sign_inv, CharTwo.add_self_eq_zero]
  · intro σ _ h hz
    obtain ⟨x,hx⟩ := fixedPoint hz ho
    apply h
    rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ x) (show A (σ x) x = 0 by rw [hx,hd]), mul_zero]

theorem even_rank (A : Matrix ι ι K) (ha : Aᵀ = A) (hd : ∀ i, A i i = 0) :
    2 ∣ A.rank := by
  obtain ⟨J,hJ,h⟩ := Transfer.principal A ha
  have hs := even_order (A.submatrix (Subtype.val : ↥J → ι) Subtype.val)
    (by rw [transpose_submatrix,ha]) (fun i => hd i) h
  rwa [Fintype.card_coe, hJ] at hs

theorem nullity_mod (A : Matrix ι ι K) (ha : Aᵀ = A) (hd : ∀ i, A i i = 0) :
    nullity A % 2 = Fintype.card ι % 2 := by
  have h := even_rank A ha hd
  have hh := rank_nullity A
  omega

omit [DecidableEq ι] [CharP K 2] in
theorem remove_one {a : ℕ} (A : Matrix ι ι K) (P : Matrix (Fin a) ι K)
    (h : nullity (fromBlocks A Pᵀ P 0) = 0) : nullity A ≤ a := by
  let f := P.mulVecLin.comp (LinearMap.ker A.mulVecLin).subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : A *ᵥ x.val = 0 := x.property
    have hz := (borderSolution A P x.val 0).mpr ⟨by rw [hx',mulVec_zero,add_zero],hx⟩
    have hi := LinearMap.ker_eq_bot'.mp (Submodule.finrank_eq_zero.mp h)
    exact Subtype.ext (funext fun j => congrFun (hi _ hz) (Sum.inl j))
  simpa only [Module.finrank_pi, Fintype.card_fin, nullity] using
    LinearMap.finrank_le_finrank_of_injective hf

omit [DecidableEq ι] [CharP K 2] in
theorem add_one {a : ℕ} (A : Matrix ι ι K) (P : Matrix (Fin a) ι K)
    (h : nullity A = 0) : nullity (fromBlocks A Pᵀ P 0) ≤ a := by
  have hi : A.rank ≤ (fromBlocks A Pᵀ P 0).rank :=
    (fromBlocks A Pᵀ P 0).rank_submatrix_le (Sum.inl : ι → ι ⊕ Fin a) Sum.inl
  have h₁ := rank_nullity A
  have h₂ := rank_nullity (fromBlocks A Pᵀ P 0)
  rw [Fintype.card_sum, Fintype.card_fin] at h₂
  omega

variable [Fintype κ] [DecidableEq κ] {r : κ → ℕ}

theorem border_parity (A : Matrix ι ι K) (ha : Aᵀ = A) (hd : ∀ i, A i i = 0)
    (P : ∀ i, Matrix (Fin (r i)) ι K) (I : Finset κ) :
    nullity (border A P I) % 2 = (Fintype.card ι + Fintype.card (Rows r I)) % 2 := by
  rw [nullity_mod _ (border_symm A ha P I), Fintype.card_sum]
  rintro (i|i)
  · exact hd i
  · rfl

theorem toggle_one (A : Matrix ι ι K) (ha : Aᵀ = A) (hd : ∀ i, A i i = 0)
    (P : ∀ i, Matrix (Fin (r i)) ι K) {I : Finset κ} {i : κ} (hi : i ∉ I)
    (hr : r i = 1) :
    (nullity (border A P I) = 0 → nullity (border A P (insert i I)) = 1) ∧
    (nullity (border A P (insert i I)) = 0 → nullity (border A P I) = 1) := by
  have h₀ := border_parity A ha hd P I
  have h₁ := border_parity A ha hd P (insert i I)
  have hc := Fintype.card_congr (addBlock (ι := ι) (r := r) hi)
  simp only [Fintype.card_sum, Fintype.card_fin,hr] at hc
  constructor
  · intro h
    have hu := add_one (border A P I) (extend (P i)) h
    rw [← nested_nullity A P hi] at hu
    omega
  · intro h
    have h' := h
    rw [nested_nullity A P hi] at h'
    have hu := remove_one _ _ h'
    omega

omit [Fintype ι] [DecidableEq ι] [CharP K 2] in
theorem all_pairs (hr : ∀ i, r i = 2) (I : Finset κ) :
    2 ∣ Fintype.card (Rows r I) := by
  induction I using Finset.induction_on with
  | empty =>
    let : IsEmpty (Rows r ∅) := ⟨fun x => Finset.notMem_empty _ x.property⟩
    simp
  | @insert i I hi ih =>
    have hc := Fintype.card_congr (Equiv.ofBijective _ (addRow_bijective (r := r) hi))
    rw [Fintype.card_sum, Fintype.card_fin, hr] at hc
    omega

end TwistCompatibility.Genus2.Minors
