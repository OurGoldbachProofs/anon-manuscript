import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CasselsTateHyperelliptic
open Module LinearMap
abbrev F := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F

variable {m n : ℕ}
def wt (x : Vec n) : F := ∑ i, x i
def weil (x y : Vec n) : F := (∑ i, x i * y i) + wt x * wt y

lemma twice (z : F) : z + z = 0 := CharTwo.add_self_eq_zero z
lemma sq (z : F) : z * z = z := by revert z; decide
lemma wt_add (x y : Vec n) : wt (x + y) = wt x + wt y := by
  simp [wt, Finset.sum_add_distrib]

theorem alternating (x : Vec n) : weil x x = 0 := by
  simp only [weil, sq]
  exact twice _

theorem left_add (x y z : Vec n) : weil (x + y) z = weil x z + weil y z := by
  simp only [weil, wt_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem symmetric (x y : Vec n) : weil x y = weil y x := by
  simp only [weil, mul_comm]

def shift (a : F) (x : Vec n) : Vec n := fun i => x i + a

lemma wt_const (hn : Even n) (a : F) : wt (fun _ : Fin n => a) = 0 := by
  obtain ⟨b, hb⟩ := hn
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hb, add_smul, twice]

lemma wt_shift (hn : Even n) (a : F) (x : Vec n) : wt (shift a x) = wt x := by
  change wt (x + fun _ => a) = _
  rw [wt_add, wt_const hn, add_zero]

theorem nondegenerate (hn : Even n) (x : Vec n) (hx : ∀ y, weil x y = 0) : x = 0 := by
  have h : x = fun _ => wt x := by
    funext i
    have t := hx (fun j => if i = j then 1 else 0)
    simp [weil, wt] at t
    change x i + wt x = 0 at t
    exact (add_right_cancel (t.trans (twice (wt x)).symm))
  have ht := congrArg wt h
  rw [wt_const hn] at ht
  exact h.trans (by rw [ht]; rfl)

-- Coordinates after deleting one distinguished leaf in each of the two odd parts.
def joined (x y : Vec m × Vec n) : F :=
  (∑ i, x.1 i * y.1 i) + (∑ i, x.2 i * y.2 i) +
    (wt x.1 + wt x.2) * (wt y.1 + wt y.2)

def glue (x : Vec m × Vec n) : Vec m × Vec n :=
  (shift (wt x.2) x.1, shift (wt x.2) x.2)

lemma glue_linear (x y : Vec m × Vec n) : glue (x + y) = glue x + glue y := by
  ext i <;> simp [glue, shift, wt_add] <;> ring

theorem glue_inverse (hn : Even n) : Function.Involutive (@glue m n) := by
  intro x
  ext i <;> simp only [glue, wt_shift hn] <;> simp [shift, add_assoc, twice]

lemma dot_shift (hn : Even n) (a b : F) (x y : Vec n) :
    (∑ i, shift a x i * shift b y i) =
    (∑ i, x i * y i) + wt x * b + a * wt y := by
  have h := wt_const hn (a*b)
  simp only [wt] at h
  simp only [shift, add_mul, mul_add, Finset.sum_add_distrib, h, add_zero, wt,
     Finset.sum_mul, Finset.mul_sum]
  ring

theorem odd_cut (hm : Even m) (hn : Even n) (x y : Vec m × Vec n) :
    joined (glue x) (glue y) = weil x.1 y.1 + weil x.2 y.2 := by
  simp only [joined, glue, dot_shift hm, dot_shift hn, wt_shift hm, wt_shift hn, weil]
  generalize wt x.1 = a; generalize wt x.2 = b
  generalize wt y.1 = c; generalize wt y.2 = d
  generalize (∑ i, x.1 i * y.1 i) = u; generalize (∑ i, x.2 i * y.2 i) = v
  revert a b c d u v
  decide

-- Swap all pairs, then restore the omitted reference coordinate to zero.
def swapLeaves (x : Vec n × Vec n) : Vec n × Vec n :=
  (shift (wt x.1 + wt x.2) x.2, shift (wt x.1 + wt x.2) x.1)

def diagonal : Vec n →ₗ[F] Vec n × Vec n := LinearMap.id.prod LinearMap.id

def diff : (Vec n × Vec n) →ₗ[F] (Vec n × Vec n) where
  toFun x := x + swapLeaves x
  map_add' x y := by
    ext i <;> simp [swapLeaves, shift, wt_add] <;> ring
  map_smul' c x := by
    ext i <;> simp [swapLeaves, shift, wt, ← Finset.mul_sum] <;> ring

theorem involution (hn : Even n) : Function.Involutive (@swapLeaves n) := by
  intro x
  ext i <;> simp only [swapLeaves, wt_shift hn, add_comm (wt x.2) (wt x.1)] <;>
    simp only [shift] <;> rw [add_assoc, twice, add_zero]

theorem isotropic (x y : Vec n) : joined (x,x) (y,y) = 0 := by
  simp only [joined, twice, zero_mul, add_zero]

theorem pair_image (hn : Even n) :
    LinearMap.range (@diff n) = LinearMap.range (@diagonal n) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(diff a).1, ?_⟩
    apply Prod.ext
    · rfl
    · funext i
      change a.1 i + (a.2 i + _) = a.2 i + (a.1 i + _)
      ring
  · rintro ⟨a,rfl⟩
    refine ⟨(shift (wt a) a, 0), ?_⟩
    have hz : wt (0 : Vec n) = 0 := by simp [wt]
    change (shift (wt a) a, (0 : Vec n)) + swapLeaves _ = (a,a)
    ext i <;> simp only [swapLeaves, wt_shift hn, hz] <;> simp [shift, add_assoc, twice]

theorem pair_kernel (hn : Even n) :
    LinearMap.ker (@diff n) = LinearMap.range (@diagonal n) := by
  have le : LinearMap.range (@diagonal n) ≤ LinearMap.ker (@diff n) := by
    rintro _ ⟨a,rfl⟩
    rw [mem_ker]
    change (a,a) + swapLeaves (a,a) = 0
    ext i <;> simp [swapLeaves, shift, twice]
  have d : finrank F (LinearMap.range (@diagonal n)) = n := by
    rw [finrank_range_of_inj (by intro x y h; exact congrArg Prod.fst h)]
    simp [Vec]
  have h := (@diff n).finrank_range_add_finrank_ker
  rw [pair_image hn, d, finrank_prod, finrank_pi, Fintype.card_fin] at h
  exact (Submodule.eq_of_le_of_finrank_eq le (by omega)).symm

theorem pair_dim (hn : Even n) : finrank F (LinearMap.range (@diff n)) = n := by
  rw [pair_image hn, finrank_range_of_inj (by intro x y h; exact congrArg Prod.fst h)]
  simp [Vec]

-- An alternating pairing in a chosen basis of a two-dimensional quotient.
theorem ct_two (A : Matrix (Fin 2) (Fin 2) F)
    (h : ∀ x, dotProduct x (A.mulVec x) = 0) :
    (A.rank = 0 ∧ finrank F (ker A.mulVecLin) = 2) ∨
    (A.rank = 2 ∧ finrank F (ker A.mulVecLin) = 0) := by
  have a := h ![1,0]
  have b := h ![0,1]
  have c := h ![1,1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b c
  have f := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at f
  change A.rank + _ = 2 at f
  by_cases v : A 0 1 = 0
  · have z : A = 0 := by
      simp [a,b,v] at c
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a,b,v,c]
    have r : A.rank = 0 := by rw [z, Matrix.rank_zero]
    exact Or.inl ⟨r, by omega⟩
  · have w : A 1 0 ≠ 0 := by intro e; simp [a,b,e] at c; exact v c
    have r := Matrix.rank_of_det_ne_zero
      (show A.det ≠ 0 by simp [Matrix.det_fin_two, a, b, v, w])
    rw [Fintype.card_fin] at r
    exact Or.inr ⟨r, by omega⟩

-- With an odd number of free coordinates on each side the constant vector
-- belongs to the kernel of the parity correction.
def correction : Vec n →ₗ[F] Vec n where
  toFun x := shift (wt x) x
  map_add' x y := by ext i; simp [shift, wt_add]; ring
  map_smul' c x := by ext i; simp [shift, wt, ← Finset.mul_sum]; ring

def constants : F →ₗ[F] Vec n where
  toFun c := fun _ => c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma wt_odd (hn : Odd n) (a : F) : wt (fun _ : Fin n => a) = a := by
  obtain ⟨k,hk⟩ := hn
  simp [wt, hk, two_mul, add_smul, twice]

theorem correct_kernel (hn : Odd n) :
    LinearMap.ker (@correction n) = LinearMap.range (@constants n) := by
  ext x
  rw [mem_ker]
  constructor
  · intro h
    refine ⟨wt x, ?_⟩
    funext i
    have he : x i + wt x = 0 := congrFun h i
    exact (add_right_cancel (he.trans (twice (wt x)).symm)).symm
  · rintro ⟨a,rfl⟩
    change shift (wt (fun _ : Fin n => a)) (fun _ => a) = 0
    rw [wt_odd hn]
    ext i
    exact twice _

theorem diff_range : LinearMap.range (@diff n) =
    (LinearMap.range (@correction n)).map diagonal := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨_,⟨y.1 + y.2,rfl⟩,?_⟩
    ext i <;> simp [diagonal, correction, shift, diff, swapLeaves, wt_add] <;> ring
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    refine ⟨(a,0),?_⟩
    have hz : wt (0 : Vec n) = 0 := by simp [wt]
    ext i <;> simp [diagonal, correction, shift, diff, swapLeaves, hz]

theorem pair_odd (hn : Odd n) :
    finrank F (LinearMap.range (@diff n)) + 1 = n ∧
    finrank F (LinearMap.ker (@diff n)) = n + 1 := by
  have hp : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
  have hc : Function.Injective (@constants n) :=
    fun _ _ he => congrFun he ⟨0,hp⟩
  have hd : Function.Injective (@diagonal n) :=
    fun _ _ he => congrArg Prod.fst he
  have h := (@correction n).finrank_range_add_finrank_ker
  rw [correct_kernel hn, finrank_range_of_inj hc, finrank_self, finrank_pi,
    Fintype.card_fin] at h
  have e := (Submodule.equivMapOfInjective (@diagonal n) hd (range correction)).finrank_eq
  rw [← diff_range] at e
  have b := (@diff n).finrank_range_add_finrank_ker
  rw [finrank_prod, finrank_pi, Fintype.card_fin] at b
  omega

theorem swap_involutive : Function.Involutive (@swapLeaves n) := by
  intro x
  have h : wt (swapLeaves x).1 + wt (swapLeaves x).2 = wt x.1 + wt x.2 := by
    simp only [swapLeaves, shift, wt, Finset.sum_add_distrib]
    rw [add_add_add_comm, twice, add_zero, add_comm]
  change (shift _ (swapLeaves x).2, shift _ (swapLeaves x).1) = x
  rw [h]
  ext i <;> simp only [swapLeaves, shift] <;> rw [add_assoc, twice, add_zero]

#print axioms wt_odd
#print axioms correct_kernel
#print axioms diff_range
#print axioms pair_odd
#print axioms swap_involutive

#print axioms twice
#print axioms sq
#print axioms wt_add
#print axioms alternating
#print axioms left_add
#print axioms symmetric
#print axioms wt_const
#print axioms wt_shift
#print axioms nondegenerate
#print axioms glue_linear
#print axioms glue_inverse
#print axioms dot_shift
#print axioms odd_cut
#print axioms involution
#print axioms isotropic
#print axioms pair_image
#print axioms pair_kernel
#print axioms pair_dim
#print axioms ct_two
end CasselsTateHyperelliptic
