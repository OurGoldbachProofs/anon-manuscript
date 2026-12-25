import AlgebraicLifting.CharTwo.EvenQTransfer

/-! # Many-parameter rank transfer for symmetric matrices

Each individual update may have rank equal to the size of the base field.
Successively choosing base-field values preserves a nonzero principal minor
of maximal order. The generic rank is therefore attained on the grid.
-/

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer.EvenQ

open Matrix MvPolynomial

variable {ι κ K F : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [CharP K 2] [Field F]

theorem transfer_family [CharP F 2] (f : K →+* F) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι K) (hb : ∀ i, (B i)ᵀ = B i)
    (hr : ∀ i, (B i).rank ≤ Fintype.card K) (z : κ → F) (s : Finset κ) :
    ∃ b : κ → K, (f.mapMatrix A + ∑ i ∈ s, correction f (B i) (z i)).rank ≤
      (A + ∑ i ∈ s, b i • B i).rank := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨0, by simpa only [Finset.sum_empty, add_zero] using (map_rank f A ha).le⟩
  | @insert i s hi ih =>
    let M := f.mapMatrix A + ∑ j ∈ s, correction f (B j) (z j)
    have hm : Mᵀ = M := by
      unfold M
      rw [transpose_add, transpose_sum,
        show (f.mapMatrix A)ᵀ = f.mapMatrix A from congrArg f.mapMatrix ha]
      simp_rw [fun j => correction_symm f (hb j) (z j)]
    obtain ⟨a, ht⟩ := transfer_rank f M hm (B i) (hb i) (hr i) (z i)
    obtain ⟨b, h⟩ := ih (A + a • B i) (by rw [transpose_add, ha, transpose_smul, hb])
    refine ⟨Function.update b i a, ?_⟩
    have he : ∑ j ∈ s, Function.update b i a j • B j = ∑ j ∈ s, b j • B j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Function.update_self, he,
      add_comm (correction f _ _), ← add_assoc, ← add_assoc]
    rw [map_add, add_right_comm] at h
    exact ht.trans h

variable [Fintype κ]

def grid (A : Matrix ι ι K) (B : κ → Matrix ι ι K) (b : κ → K) :=
  A + ∑ i, b i • B i

def lifted (A : Matrix ι ι K) (B : κ → Matrix ι ι K) : Matrix ι ι (MvPolynomial κ K) :=
  C.mapMatrix A + ∑ i, correction C (B i) (X i)

def genericMatrix (A : Matrix ι ι K) (B : κ → Matrix ι ι K) :=
  (algebraMap (MvPolynomial κ K) (FractionRing (MvPolynomial κ K))).mapMatrix (lifted A B)

theorem map_lifted (f : MvPolynomial κ K →+* F) (A : Matrix ι ι K) (B : κ → Matrix ι ι K) :
    f.mapMatrix (lifted A B) = (f.comp C).mapMatrix A +
      ∑ i, correction (f.comp C) (B i) (f (X i)) := by
  rw [lifted, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ext j k
  simp [correction, vecMulVec_apply]

theorem on_grid (A : Matrix ι ι K) (B : κ → Matrix ι ι K) (b : κ → K) :
    (eval b).mapMatrix (lifted A B) = grid A B b := by
  rw [map_lifted]
  have e : (eval b).comp C = RingHom.id K := by ext; simp
  simp only [e, eval_X]
  unfold grid
  congr 1
  exact Finset.sum_congr rfl fun i _ => correction_eval (RingHom.id K) (B i) (b i)

theorem rank_specialization (A : Matrix ι ι K) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι K) (hb : ∀ i, (B i)ᵀ = B i) (b : κ → K) :
    (grid A B b).rank ≤ (genericMatrix A B).rank := by
  have hs : (grid A B b)ᵀ = grid A B b := by simp [grid, transpose_sum, ha, hb]
  obtain ⟨P, hp, hd⟩ := principal _ hs
  let e := (Subtype.val : ↥P → ι)
  let f := algebraMap (MvPolynomial κ K) (FractionRing (MvPolynomial κ K))
  have hn : ((genericMatrix A B).submatrix e e).det ≠ 0 := by
    change (f.mapMatrix ((lifted A B).submatrix e e)).det ≠ 0
    rw [← RingHom.map_det, map_ne_zero_iff f (IsFractionRing.injective _ _)]
    intro hz
    apply hd
    rw [← on_grid]
    change ((eval b).mapMatrix ((lifted A B).submatrix e e)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  simpa only [Fintype.card_coe, hp] using minor_le _ e hn

theorem maximum_rank (A : Matrix ι ι K) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι K) (hb : ∀ i, (B i)ᵀ = B i)
    (hr : ∀ i, (B i).rank ≤ Fintype.card K) :
    IsGreatest (Set.range fun b => (grid A B b).rank) (genericMatrix A B).rank := by
  let f := algebraMap (MvPolynomial κ K) (FractionRing (MvPolynomial κ K))
  obtain ⟨b, h⟩ := transfer_family (f.comp C) A ha B hb hr (fun i => f (X i)) Finset.univ
  have hu := rank_specialization A ha B hb
  refine ⟨⟨b, (hu b).antisymm ?_⟩, ?_⟩
  · rw [genericMatrix, map_lifted]
    exact h
  · rintro _ ⟨c, rfl⟩
    exact hu c

end AlgebraicLifting.CharTwo.Transfer.EvenQ
