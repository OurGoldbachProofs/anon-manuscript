import AlgebraicLifting.MultiResV8.GridLabels

/-! Distinct hyperplane parameters give an explicit product of projective interpolation grids. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β I K : Type} [Fintype ι] [Fintype β] [Fintype I] [DecidableEq β] [Field K]

abbrev Params (ι β K : Type) := (Option ι × Label β) ↪ K

def params (ι β K : Type) [Fintype ι] [Fintype β] [Infinite K] :
    Params ι β K := by
  let e := Countable.exists_injective_nat (Option ι × Label β)
  exact (⟨e.choose,e.choose_spec⟩ : _ ↪ ℕ).trans (Infinite.natEmbedding _)

open scoped Classical

def rootsIn (t : Params ι β K) (r : I ↪ Option ι) (a : I → Label β) (j : β) :=
  (univ.filter (fun i => (a i).1 = j)).image (fun i => t (r i,a i))

omit [Fintype ι] [Fintype β] [Field K] in
theorem roots_card (t : Params ι β K) (r : I ↪ Option ι) (a : I → Label β) (j : β) :
    (rootsIn t r a j).card = blockPowers (fun i => (a i).1) j := by
  rw [rootsIn,card_image_of_injective _ (by
    intro i k h; exact r.injective (congrArg Prod.fst (t.injective h))),
    blockPowers_apply,Fintype.card_subtype]

omit [Fintype ι] [Fintype β] [Field K] in
theorem roots_iff (t : Params ι β K) (r : I ↪ Option ι) (a : I → Label β)
    (i : Option ι) (b : Label β) :
    t (i,b) ∈ rootsIn t r a b.1 ↔ ∃ k, r k = i ∧ a k = b := by
  simp only [rootsIn,mem_image,mem_filter,mem_univ,true_and,EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  exact exists_congr fun k => ⟨fun h => h.2,fun h => ⟨congrArg Prod.fst h.2,h⟩⟩

def gridPoly (t : Params ι β K) (r : I ↪ Option ι) (a : I → Label β) (j : β) :=
  ∏ v ∈ rootsIn t r a j, (Polynomial.X - Polynomial.C v)

def gridPoint (τ : ι → β) (t : Params ι β K) (r : I ↪ Option ι) (a : I → Label β) :
    β ⊕ ι → K :=
  Sum.elim (fun j => (gridPoly t r a j).coeff (dimB τ j))
    (fun u => (gridPoly t r a (τ u)).coeff
      (Fintype.equivFin {k // τ k = τ u} ⟨u,rfl⟩).val)

variable {τ : ι → β} {a : I → Label β} (t : Params ι β K) (r : I ↪ Option ι)

omit [Fintype β] in
theorem grid_degree (h : blockPowers (fun i => (a i).1) = blockPowers τ) (j : β) :
    (gridPoly t r a j).natDegree = dimB τ j := by
  rw [gridPoly,Polynomial.natDegree_prod_of_monic _ _ (fun v _ => Polynomial.monic_X_sub_C v)]
  simp only [Polynomial.natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,roots_card,h,
    blockPowers_apply]

omit [Fintype β] in
theorem grid_unit (h : blockPowers (fun i => (a i).1) = blockPowers τ) (j : β) :
    gridPoint τ t r a (.inl j) = 1 := by
  change (gridPoly t r a j).coeff (dimB τ j) = 1
  rw [← grid_degree t r h,Polynomial.coeff_natDegree]
  exact Polynomial.monic_prod_X_sub_C id _

omit [Fintype β] in
theorem grid_read (h : blockPowers (fun i => (a i).1) = blockPowers τ) (j : β) :
    readBlock τ j (gridPoint τ t r a) = gridPoly t r a j := by
  ext n
  rcases lt_trichotomy n (dimB τ j) with hn|hn|hn
  · obtain ⟨u,hu⟩ := (Fintype.equivFin {k // τ k = j}).surjective ⟨n,hn⟩
    have he := read_coeff τ j (gridPoint τ t r a) u
    rw [hu] at he
    rw [show n = (⟨n,hn⟩ : Fin (dimB τ j)).val from rfl,he]
    obtain ⟨u,rfl⟩ := u
    simp only [gridPoint,Sum.elim_inr,hu]
  · rw [hn,read_top]; rfl
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((read_bound _ _ _).trans_lt hn),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [grid_degree t r h]; exact hn)]

def factor (τ : ι → β) (t : Params ι β K) (i : Option ι) (b : Label β) : Poly τ K :=
  linear τ b.1 (t (i,b))

def split (τ : ι → β) (t : Params ι β K) (i : Option ι) (s : Finset (Label β)) :
    Poly τ K := ∏ b ∈ s, factor τ t i b

omit [Fintype β] in
theorem split_hom (i : Option ι) (s : Finset (Label β)) :
    BlockHomogeneous (Sum.elim id τ) (multiplicityB s) (split τ t i s) :=
  fun j => IsWeightedHomogeneous.prod _ _ _ (fun b _ => linear_hom τ b.1 _ j)

omit [Fintype β] in
theorem factor_zero (h : blockPowers (fun i => (a i).1) = blockPowers τ)
    (i : Option ι) (b : Label β) :
    eval (gridPoint τ t r a) (factor τ t i b) = 0 ↔ ∃ k, r k = i ∧ a k = b := by
  rw [factor,linear_eval,grid_read t r h,gridPoly,Polynomial.eval_prod,← roots_iff t r a i b]
  simp [prod_eq_zero_iff,sub_eq_zero]

omit [Fintype β] in
theorem split_zero (h : blockPowers (fun i => (a i).1) = blockPowers τ)
    (i : Option ι) (s : Finset (Label β)) :
    eval (gridPoint τ t r a) (split τ t i s) = 0 ↔ ∃ k, r k = i ∧ a k ∈ s := by
  simp only [split,map_prod,prod_eq_zero_iff,factor_zero t r h]
  exact ⟨fun ⟨_,hs,k,hk,he⟩ => ⟨k,hk,he.symm ▸ hs⟩,
    fun ⟨k,hk,hs⟩ => ⟨a k,hs,k,hk,rfl⟩⟩

end AlgebraicLifting.MultiResV8
