import CasselsTateHyperelliptic.Pencil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CasselsTateHyperelliptic
open Matrix MvPolynomial
variable {F K R : Type} [Field F] [Field K] [CommRing R] {n : ℕ} {ι : Type}

theorem special (M : Mat R n) (f : R →+* F) (c : F →+* R) (fc : ∀ a, f (c a) = a)
    (g : R →+* K) (inj : Function.Injective g) :
    (f.mapMatrix M).rank ≤ (g.mapMatrix M).rank := by
  obtain ⟨V,U,e,_,_,h⟩ := (f.mapMatrix M).exists_rank_normal_form
  let r := (f.mapMatrix M).rank
  let i : Fin r → Fin n := fun j => e.symm (Sum.inl j)
  let T := c.mapMatrix V * M * c.mapMatrix U
  have hf (A : Mat F n) : f.mapMatrix (c.mapMatrix A) = A := by
    ext a b
    exact fc _
  have ht : f.mapMatrix T = V * f.mapMatrix M * U := by
    simp only [T, map_mul, hf]
  have sub : f.mapMatrix (T.submatrix i i) = 1 := by
    change (f.mapMatrix T).submatrix i i = _
    rw [ht, h]
    ext a b
    simp only [submatrix_apply, i, Equiv.apply_symm_apply, fromBlocks_apply₁₁]
  have hd : (T.submatrix i i).det ≠ 0 := by
    intro z
    have d := f.map_det (T.submatrix i i)
    rw [sub, z, map_zero, det_one] at d
    exact zero_ne_one d
  have hgd : (g.mapMatrix (T.submatrix i i)).det ≠ 0 := by
    rw [← g.map_det]
    exact fun z => hd (inj (z.trans (map_zero g).symm))
  have q := rank_of_det_ne_zero hgd
  rw [Fintype.card_fin] at q
  change ((g.mapMatrix T).submatrix i i).rank = r at q
  calc
    _ = ((g.mapMatrix T).submatrix i i).rank := q.symm
    _ ≤ (g.mapMatrix T).rank := rank_submatrix_le _ _ _
    _ ≤ _ := by
      simp only [T, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem scalar_le (A : Mat F n) (g : F →+* K) : (g.mapMatrix A).rank ≤ A.rank := by
  classical
  obtain ⟨V,U,e,hv,hu,h⟩ := A.exists_rank_normal_form
  let p : Fin A.rank → Fin n := fun j => e.symm (Sum.inl j)
  have pi : Function.Injective p := e.symm.injective.comp Sum.inl_injective
  let s := Finset.univ.image p
  have hcard : s.card = A.rank := by simp [s, Finset.card_image_of_injective _ pi]
  have bound : (g.mapMatrix (V*A*U)).rank ≤ s.card := by
    apply rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ s at hi
    funext j
    rw [h]
    change g ((fromBlocks 1 0 0 0).submatrix e e i j) = 0
    rw [submatrix_apply]
    cases he : e i with
    | inl a =>
      exact False.elim (hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by
        simp [p, ← he]⟩))
    | inr a => cases e j <;> simp
  rw [map_mul, map_mul, rank_mul_eq_left_of_isUnit_det _ _
    ((isUnit_iff_isUnit_det _).mp (hu.map g.mapMatrix)),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (hv.map g.mapMatrix)),
    hcard] at bound
  exact bound

def pencil (A : Mat R n) (B : ι → Mat R n) (I : Finset ι) (x : ι → R) :=
  A + ∑ i ∈ I, x i • B i

lemma image (f : R →+* K) (A : Mat R n) (B : ι → Mat R n) (I : Finset ι) (x : ι → R) :
    f.mapMatrix (pencil A B I x) =
      pencil (f.mapMatrix A) (fun i => f.mapMatrix (B i)) I (fun i => f (x i)) := by
  simp only [pencil, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ext a b
  exact map_mul f _ _

def block (A : Mat F n) : Prop :=
  (∃ u, A = vecMulVec u u) ∨ (∃ u v, A = vecMulVec u v + vecMulVec v u)

lemma block_image [CharP K 2] (g : F →+* K) (B : Mat F n) (h : block B) :
    (g.mapMatrix B).IsSymm ∧ thin (g.mapMatrix B) := by
  have f (u v : Col F n) :
      g.mapMatrix (vecMulVec u v) = vecMulVec (g ∘ u) (g ∘ v) := by
    ext a b
    exact map_mul g _ _
  rcases h with ⟨u,rfl⟩ | ⟨u,v,rfl⟩
  · rw [f]
    exact ⟨by ext a b; simp [vecMulVec, mul_comm], singleton_thin _⟩
  rw [map_add,f,f]
  exact ⟨by ext a b; simp [vecMulVec]; ring, pair_thin _ _⟩

-- The extension K contains the polynomial ring injectively. In particular it can
-- be its fraction field. The binary witness and its rank live over the base field.
theorem generic_rank [CharP K 2] (A : Mat F n) (B : ι → Mat F n) (I : Finset ι)
    (hA : A.IsSymm) (hB : ∀ i, block (B i))
    (g : MvPolynomial ι F →+* K) (inj : Function.Injective g) :
    let f := g.comp (C : F →+* MvPolynomial ι F)
    let r := (pencil (f.mapMatrix A) (fun i => f.mapMatrix (B i)) I (fun i => g (X i))).rank
    (∀ t : ι → F, (pencil A B I t).rank ≤ r) ∧
    (∃ e : ι → F, (∀ i, e i = 0 ∨ e i = 1) ∧ (pencil A B I e).rank = r) := by
  classical
  intro f r
  have upper (t : ι → F) : (pencil A B I t).rank ≤ r := by
    let c := (C : F →+* MvPolynomial ι F)
    let P := pencil (c.mapMatrix A) (fun i => c.mapMatrix (B i)) I X
    have a := special P (eval t) c eval_C g inj
    have h (M : Mat F n) : (eval t).mapMatrix (c.mapMatrix M) = M := by
      ext i j
      exact eval_C _
    simp only [P, image, h, eval_X] at a
    exact a
  refine ⟨upper, ?_⟩
  have sym : (f.mapMatrix A).IsSymm := by
    unfold Matrix.IsSymm
    rw [RingHom.mapMatrix_apply, ← transpose_map, hA.eq]
  obtain ⟨x,hx,le⟩ := binary (f.mapMatrix A) (fun i => f.mapMatrix (B i)) sym
    (fun i => block_image f _ (hB i)) I (fun i => g (X i))
  let e : ι → F := fun i => if x i = 0 then 0 else 1
  have fe : (fun i => f (e i)) = x := by
    funext i
    rcases hx i with h|h <;> simp [e,h]
  refine ⟨e, fun i => by by_cases z : x i = 0 <;> simp [e, z], le_antisymm (upper e) ?_⟩
  have last := scalar_le (pencil A B I e) f
  rw [image,fe] at last
  exact le.trans last

noncomputable def excess (c : ℕ) (M : Mat F n) :=
  c + Module.finrank F (LinearMap.ker M.mulVecLin)

lemma excess_eq (c : ℕ) (M : Mat F n) : excess c M = c + n - M.rank := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = n at h
  unfold excess
  omega

-- The same minimum is attained over the binary cube and over the whole
-- extension field, even when the small symmetric updates are dependent.
theorem least_nullity [CharP K 2] (A : Mat F n) (B : ι → Mat F n) (I : Finset ι)
    (hA : A.IsSymm) (hB : ∀ i, block (B i)) (c : ℕ)
    (g : MvPolynomial ι F →+* K) (inj : Function.Injective g) :
    let f := g.comp (C : F →+* MvPolynomial ι F)
    let Q := pencil (f.mapMatrix A) (fun i => f.mapMatrix (B i)) I
    let r := (Q (fun i => g (X i))).rank
    IsLeast {s | ∃ t : ι → F, (∀ i, t i = 0 ∨ t i = 1) ∧ s = excess c (pencil A B I t)}
      (c + n - r) ∧ IsLeast {s | ∃ t : ι → K, s = excess c (Q t)} (c + n - r) := by
  classical
  intro f Q r
  obtain ⟨upper,e,he,eq⟩ := generic_rank A B I hA hB g inj
  change (pencil A B I e).rank = r at eq
  constructor
  · constructor
    · exact ⟨e,he,by rw [excess_eq,eq]⟩
    · rintro _ ⟨t,_,rfl⟩
      rw [excess_eq]
      exact Nat.sub_le_sub_left (upper t) _
  · constructor
    · exact ⟨fun i => g (X i), (excess_eq c _).symm⟩
    · rintro _ ⟨t,rfl⟩
      have sym : (f.mapMatrix A).IsSymm := by
        unfold Matrix.IsSymm
        rw [RingHom.mapMatrix_apply, ← transpose_map, hA.eq]
      obtain ⟨u,hu,le⟩ := binary (f.mapMatrix A) (fun i => f.mapMatrix (B i)) sym
        (fun i => block_image f _ (hB i)) I t
      let v : ι → F := fun i => if u i = 0 then 0 else 1
      have ev : (fun i => f (v i)) = u := by
        funext i
        rcases hu i with h|h <;> simp [v,h]
      have h := scalar_le (pencil A B I v) f
      rw [image,ev] at h
      rw [excess_eq]
      exact Nat.sub_le_sub_left (le.trans (h.trans (upper v))) _

#print axioms excess_eq
#print axioms least_nullity

#print axioms special
#print axioms scalar_le
#print axioms image
#print axioms block_image
#print axioms generic_rank
end CasselsTateHyperelliptic
