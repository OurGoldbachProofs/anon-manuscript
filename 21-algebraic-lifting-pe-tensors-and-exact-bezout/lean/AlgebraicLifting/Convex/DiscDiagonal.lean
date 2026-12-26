import AlgebraicLifting.Convex.DiscOrthogonal
import AlgebraicLifting.Convex.DiscAveraging

/-! # Principal-minor induction on diagonal test matrices

The lower-dimensional orthogonal-complement bound is applied to every
principal minor. For a nonconstant vector at least one deletion still has
two distinct entries, giving a strict summand. Averaging then yields strict
negativity on the centered diagonal subspace.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ
local notation "Small" => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ
local notation "Vec" => Fin (n + 3) → ℝ

theorem mixedDisc_cons_perm (B : Mat) (A : Fin (n + 2) → Mat)
    (e : Equiv.Perm (Fin (n + 2))) :
    mixedDisc (vecCons B (A ∘ e)) = mixedDisc (vecCons B A) := by
  have h : vecCons B (A ∘ e) = vecCons B A ∘ Equiv.Perm.decomposeFin.symm (0, e) := by
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp
  rw [h, mixedDisc_perm]

theorem discPair_cycle (A : Fin n → Mat) (B C D : Mat) :
    discPair (vecCons B A) C D = discPair (vecCons D A) B C := by
  have h := mixedDisc_cons_perm C (vecCons D (vecCons B A)) (Equiv.swap 0 1)
  rw [cons_cons_comp_swap_zero_one] at h
  rw [discPair_symm (vecCons D A)]
  exact h.symm

def minorTail (A : Fin n → Mat) (i : Fin (n + 3)) : Fin n → Small :=
  fun k => omitIndex i (A k)

theorem minorTail_pos {A : Fin n → Mat} (ha : ∀ k, (A k).PosDef) (i : Fin (n + 3)) :
    ∀ k, (minorTail A i k).PosDef :=
  fun k => (ha k).submatrix Fin.succAbove_right_injective

theorem omitIndex_pair (A : Fin n → Mat) (B C : Mat) (i : Fin (n + 3)) :
    (fun k => omitIndex i (vecCons B (vecCons C A) k)) =
      vecCons (omitIndex i B) (vecCons (omitIndex i C) (minorTail A i)) := by
  funext k
  refine Fin.cases rfl (fun j => ?_) k
  exact Fin.cases rfl (fun _ => rfl) j

/-- Unnormalized rows for the averaging step. -/
def minorRows (A : Fin n → Mat) : (Vec) →ₗ[ℝ] (Vec) where
  toFun x i := discPair (minorTail A i) (diagonal (x ∘ i.succAbove)) 1
  map_add' x y := by
    funext i
    rw [Pi.add_apply, ← discPair_add, diagonal_add]
    rfl
  map_smul' r x := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← discPair_smul, ← diagonal_smul]
    rfl

theorem minorRows_apply (A : Fin n → Mat) (x : Vec) (i : Fin (n + 3)) :
    minorRows A x i = discPair (minorTail A i) 1 (diagonal (x ∘ i.succAbove)) :=
  discPair_symm _ _ _

theorem minorRows_one (A : Fin n → Mat) (i : Fin (n + 3)) :
    minorRows A 1 i = discPair (minorTail A i) 1 1 := by
  rw [minorRows_apply, show ((1 : Vec) ∘ i.succAbove) = fun _ => 1 from rfl, diagonal_one]

theorem minorRows_pos {A : Fin n → Mat} (ha : ∀ k, (A k).PosDef) (i : Fin (n + 3)) :
    0 < minorRows A 1 i := by
  rw [minorRows_one]
  exact discPair_pos _ (minorTail_pos ha i) PosDef.one PosDef.one

theorem minorRows_nonneg {A : Fin n → Mat} (ha : ∀ k, (A k).PosDef)
    (x : Vec) (hx : 0 ≤ x) : 0 ≤ minorRows A x := by
  intro i
  rw [minorRows_apply]
  refine mixedDisc_nonneg _ fun j => ?_
  refine Fin.cases PosSemidef.one (fun k => ?_) j
  exact Fin.cases (PosSemidef.diagonal (fun _ => hx _))
    (fun p => (minorTail_pos ha i p).posSemidef) k

theorem minorRows_dot (A : Fin n → Mat) (x y : Vec) :
    x ⬝ᵥ minorRows A y =
    (n + 3 : ℝ) * discPair (vecCons 1 A) (diagonal x) (diagonal y) := by
  have h := mixedDisc_diagonal (vecCons (diagonal y) (vecCons 1 A)) x
  rw [show (↑(n + 1 : ℕ) + 2 : ℝ) = n + 3 by push_cast; ring] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun i _ => congrArg (x i * ·) ?_
  rw [omitIndex_pair, omitIndex_diagonal, omitIndex_one]
  rfl

theorem minorRows_symmetric (A : Fin n → Mat) (x y : Vec) :
    x ⬝ᵥ minorRows A y = y ⬝ᵥ minorRows A x := by
  rw [minorRows_dot, minorRows_dot, discPair_symm]

theorem minorRows_quadratic (A : Fin n → Mat) (x : Vec) :
    x ⬝ᵥ minorRows A x = ∑ i, discPair (minorTail A i)
      (diagonal (x ∘ i.succAbove)) (diagonal (x ∘ i.succAbove)) := by
  rw [minorRows_dot, discPair_cycle]
  have h := mixedDisc_one (vecCons (diagonal x) (vecCons (diagonal x) A))
  rw [show (↑(n + 1 : ℕ) + 2 : ℝ) = n + 3 by push_cast; ring] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  rw [omitIndex_pair, omitIndex_diagonal]
  rfl

theorem exists_nonconstant_minor {w x : Vec} (hw : ∀ i, 0 < w i)
    (hx : x ⬝ᵥ w = 0) (hn : x ≠ 0) :
    ∃ i : Fin (n + 3), ¬ ∃ t : ℝ, diagonal (x ∘ i.succAbove) = t • (1 : Small) := by
  have hne : ∃ p q, x p ≠ x q := by
    by_contra! h
    have he : x = x 0 • (1 : Vec) := funext fun i => by
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, h i 0]
    have hp : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
    conv_lhs at hx => rw [he, smul_dotProduct, one_dotProduct, smul_eq_mul]
    have he' := (mul_eq_zero.mp hx).resolve_right hp.ne'
    exact hn (he.trans (by rw [he', zero_smul]))
  obtain ⟨p,q,hpq⟩ := hne
  obtain ⟨i,hip,hiq⟩ := Fin.exists_ne_and_ne_of_two_lt p q (by omega)
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hip.symm
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hiq.symm
  refine ⟨i, ?_⟩
  rintro ⟨t, ht⟩
  have h (j : Fin (n + 2)) : x (i.succAbove j) = t := by
    simpa using congrArg (fun M => M j j) ht
  exact hpq (by rw [← ha, ← hb, h, h])

theorem minorRows_strict (A : Fin n → Mat) (ha : ∀ k, (A k).PosDef)
    (hneg : ∀ i, discNegative (minorTail A i) 1)
    (x : Vec) (hx : x ⬝ᵥ minorRows A 1 = 0) (hn : x ≠ 0) :
    x ⬝ᵥ minorRows A x < ∑ i, (minorRows A x i) ^ 2 / minorRows A 1 i := by
  have h (i : Fin (n + 3)) := (hneg i).bound (minorTail_pos ha i)
    PosDef.one (isSymm_diagonal (x ∘ i.succAbove))
  rw [minorRows_quadratic]
  apply sum_lt_sum
  · intro i _
    rw [minorRows_one, minorRows_apply]
    exact (h i).1
  · obtain ⟨i, hi⟩ := exists_nonconstant_minor (minorRows_pos ha) hx hn
    refine ⟨i, mem_univ _, ?_⟩
    rw [minorRows_one, minorRows_apply]
    exact (h i).2 hi

theorem discNegative_diagonal (A : Fin n → Mat) (ha : ∀ k, (A k).PosDef)
    (hneg : ∀ i, discNegative (minorTail A i) 1)
    (x : Vec) (hx : discPair (vecCons 1 A) 1 (diagonal x) = 0)
    (hn : diagonal x ≠ 0) :
    discPair (vecCons 1 A) (diagonal x) (diagonal x) < 0 := by
  have hw : x ⬝ᵥ minorRows A 1 = 0 := by
    rw [minorRows_dot, show (1 : Vec) = fun _ => 1 from rfl,
      diagonal_one, discPair_symm, hx, mul_zero]
  have h := negative_on_centered (minorRows A) (minorRows_symmetric A) (minorRows_pos ha)
    (minorRows_nonneg ha) (minorRows_strict A ha hneg) hw (fun he => hn (by rw [he]; simp))
  rw [minorRows_dot] at h
  exact neg_of_mul_neg_right h (by positivity)

end AlgebraicLifting.Convex
