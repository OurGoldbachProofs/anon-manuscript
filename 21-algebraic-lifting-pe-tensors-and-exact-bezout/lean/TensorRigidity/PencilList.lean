import TensorRigidity.PencilListProject
import TensorRigidity.PencilListSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K m J : Type*} [Field K] [Fintype m] [Fintype J] [DecidableEq J]

/-- A uniform origin estimate for affine equivariant tensor families in
every dimension up to n. Neither a centre nor a list occurs in this input. -/
def OriginBound (K J : Type*) [Field K] [Fintype J] [DecidableEq J] (n r N : ℕ) : Prop :=
  ∀ k ≤ n, ∀ (U : (Fin k → K) →ₗ[K] Matrix (Fin k) (J → Fin k) K)
    (B : Matrix (Fin k) (J → Fin k) K),
    (∀ y, HasForm (U y + B) y) →
    (∀ y, TransitiveSlots (U y + B)) →
    Nat.card {y // (U y + B).rank ≤ r} ≤ N

theorem error_rank (T : (m → K) →ₗ[K] Matrix m (J → m) K)
    (D : Matrix m (J → m) K) (t₀ : m → K) {k : ℕ} (P : Matrix (Fin k) m K)
    (hP : P * (T t₀ - D) = 0) (x : m → K) :
    (allSlots J P (T (x - t₀))).rank ≤ (T x - D).rank := by
  have he : allSlots J P (T t₀ - D) = 0 := by
    change (P * (T t₀ - D)) * (Matrix.of
      (fun (t : J → m) (u : J → Fin k) => ∏ j, P (u j) (t j))) = 0
    rw [hP, Matrix.zero_mul]
  rw [map_sub, show T x - T t₀ = (T x - D) - (T t₀ - D) by abel,
    map_sub, he, sub_zero]
  exact slots_rank P _

variable [Fintype K] {p e r N : ℕ} [ExpChar K p]

/-- An arbitrary matrix centre costs at most q^a, where a is the rank
of any one hit. No symmetry of the centre is required. -/
theorem list_with_witness (hd : Fintype.card (Option J) = p ^ e)
    (T : (m → K) →ₗ[K] Matrix m (J → m) K)
    (hT : ∀ x, HasForm (T x) x) (hs : ∀ x, TransitiveSlots (T x))
    (H : OriginBound K J (Fintype.card m) r N)
    (D : Matrix m (J → m) K) (t₀ : m → K) :
    Nat.card {x // (T x - D).rank ≤ r} ≤ Fintype.card K ^ (T t₀ - D).rank * N := by
  classical
  let g := iterateFrobeniusEquiv K p e
  obtain ⟨k,hk,P,hP,hQ,hkQ⟩ := quotient_error (T t₀ - D) g
  let Q := (P.map g).mulVecLin
  obtain ⟨S,hS⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.mpr hQ)
  let L : {x // (T x - D).rank ≤ r} → (m → K) := fun x => x.val - t₀
  let F := (allSlots J P).comp T
  let G := fun v => (F v).rank ≤ r
  have hi : Function.Injective L := by
    intro x y h
    exact Subtype.ext (sub_left_inj.mp h)
  have hg (x : {x // (T x - D).rank ≤ r}) : G (L x) :=
    (error_rank T D t₀ P hP x.val).trans x.property
  rw [← hkQ]
  apply split_count L hi Q S hS G hg
  intro u
  have he (y : Fin k → K) : (F.comp S) y + F u.val = F (S y + u.val) := by
    rw [map_add, LinearMap.comp_apply]
  have hf (y : Fin k → K) : HasForm ((F.comp S) y + F u.val) y := by
    rw [he]
    have hy : Q (S y + u.val) = y := by
      rw [map_add, show Q (S y) = y from LinearMap.congr_fun hS y, mem_ker.mp u.property,
        add_zero]
    have h := slots_form P _ _ (hT (S y + u.val)) hd
    change HasForm (F (S y + u.val)) (Q (S y + u.val)) at h
    rw [hy] at h
    exact h
  have ht (y : Fin k → K) : TransitiveSlots ((F.comp S) y + F u.val) := by
    rw [he]
    exact slots_transitive P _ (hs (S y + u.val))
  have h := H k hk (F.comp S) (F u.val) hf ht
  simp_rw [he] at h
  exact h

theorem arbitrary_center (hd : Fintype.card (Option J) = p ^ e)
    (T : (m → K) →ₗ[K] Matrix m (J → m) K)
    (hT : ∀ x, HasForm (T x) x) (hs : ∀ x, TransitiveSlots (T x))
    (H : OriginBound K J (Fintype.card m) r N)
    (D : Matrix m (J → m) K) :
    Nat.card {x // (T x - D).rank ≤ r} ≤ Fintype.card K ^ r * N := by
  by_cases h : ∃ x, (T x - D).rank ≤ r
  · obtain ⟨x,hx⟩ := h
    exact (list_with_witness hd T hT hs H D x).trans
      (Nat.mul_le_mul_right N (Nat.pow_le_pow_right Fintype.card_pos hx))
  let : IsEmpty {x // (T x - D).rank ≤ r} :=
    ⟨fun x => h ⟨x.val, x.property⟩⟩
  simp

end TensorRigidity.Pencil
