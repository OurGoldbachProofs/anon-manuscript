module
public import Mathlib.RingTheory.LaurentSeries
public import QuarticDelPezzoFinalClosure.QdfPfaffian
public import QuarticDelPezzoFinalClosure.QdfInterpolation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

noncomputable section
variable {K I J : Type} [Field K] [CharP K 2] [Fintype I] [LinearOrder I]

def stepForm (u v : I → K) :=
  Matrix.vecMulVec u v + Matrix.vecMulVec v u

omit [Fintype I] [LinearOrder I] [CharP K 2] in
theorem stepSym (u v : I → K) : (stepForm u v).IsSymm := by
  apply Matrix.ext
  intro i j
  change u j * v i + v j * u i = u i * v j + v i * u j
  ring

omit [Fintype I] [LinearOrder I] in
theorem stepDiag (u v : I → K) (i : I) : stepForm u v i i = 0 := by
  change u i * v i + v i * u i = 0
  rw [mul_comm,CharTwo.add_self_eq_zero]

def family (A : Matrix I I K) (u v : J → I → K) (S : Finset J)
    (x : J → K) := A + ∑ j ∈ S, x j • stepForm (u j) (v j)

omit [CharP K 2] [LinearOrder I] [Fintype I] in
theorem familySym (A : Matrix I I K) (u v : J → I → K) (S : Finset J)
    (x : J → K) (ha : A.IsSymm) : (family A u v S x).IsSymm := by
  unfold Matrix.IsSymm family
  rw [Matrix.transpose_add,ha.eq,Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_smul,(stepSym _ _).eq]

omit [LinearOrder I] [Fintype I] in
theorem familyDiag (A : Matrix I I K) (u v : J → I → K) (S : Finset J)
    (x : J → K) (ha : ∀ i, A i i = 0) (i : I) : family A u v S x i i = 0 := by
  simp [family,Matrix.sum_apply,ha,stepDiag]

theorem bits (u v : J → I → K) (S : Finset J)
    (A : Matrix I I K) (ha : A.IsSymm) (x : J → K)
    (nz : (family A u v S x).det ≠ 0) :
    ∃ b : J → Bool, (family A u v S (fun j => if b j then 1 else 0)).det ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => false,by simpa [family] using nz⟩
  | @insert j S hj ih =>
    have e (y : J → K) : family A u v (insert j S) y =
        family A u v S y + y j • stepForm (u j) (v j) := by
      rw [family,family,Finset.sum_insert hj,← add_assoc,add_right_comm]
    rw [e] at nz
    obtain ⟨c,hc⟩ : ∃ c : Bool, (family A u v S x +
        (if c then (1:K) else 0) • stepForm (u j) (v j)).det ≠ 0 := by
      by_contra! no
      have a := no false
      have b := no true
      simp only [Bool.false_eq_true,↓reduceIte,zero_smul,add_zero] at a
      simp only [↓reduceIte,one_smul] at b
      apply nz
      rw [show (family A u v S x + x j • stepForm (u j) (v j)).det = _
          from Interpolation.two _ (familySym A u v S x ha) (u j) (v j) (x j)]
      unfold stepForm at b
      simp [a,b]
    let D := (if c then (1:K) else 0) • stepForm (u j) (v j)
    have sym : (A+D).IsSymm := by
      unfold Matrix.IsSymm D
      rw [Matrix.transpose_add, ha.eq,Matrix.transpose_smul,(stepSym _ _).eq]
    have ne : (family (A+D) u v S x).det ≠ 0 := by
      rw [family,add_right_comm]
      exact hc
    obtain ⟨b,hb⟩ := ih (A+D) sym ne
    refine ⟨Function.update b j c,?_⟩
    rw [e,Function.update_self]
    have he : family A u v S (fun l => if Function.update b j c l then 1 else 0) =
        family A u v S (fun l => if b l then 1 else 0) := by
      unfold family
      congr 1
      exact Finset.sum_congr rfl fun l hl => by
        simp only [Function.update_of_ne (show l ≠ j from fun g => hj (g ▸ hl))]
    rw [he,family,add_right_comm]
    exact hb

/-- The first coordinate is the prescribed null space. -/
def pinned {P : Type} (A : Matrix I I K) (x : P × (I → K)) : I → K :=
  A.mulVec x.2

theorem pinned_pf (P : Type) [Nonempty P] (A : Matrix I I K)
    (ha : A.IsSymm) (hd : ∀ i, A i i = 0) :
    Matching.pf A ≠ 0 ↔ ∀ x : P × (I → K), pinned A x = 0 ↔ x.2 = 0 := by
  rw [Matching.nonsingular A ha hd]
  constructor
  · exact fun h x => ⟨fun hz => h (hz.trans (Matrix.mulVec_zero A).symm),
      fun e => by rw [pinned,e,Matrix.mulVec_zero]⟩
  intro h x y e
  obtain ⟨z⟩ := ‹Nonempty P›
  exact sub_eq_zero.mp ((h (z,x-y)).mp (by
    change A.mulVec (x-y) = 0
    rw [Matrix.mulVec_sub,e,sub_self]))

theorem charSeries : CharP (LaurentSeries K) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  simpa only [map_ofNat,map_zero] using
    congrArg (HahnSeries.C (Γ := ℤ) : K →+* LaurentSeries K) (CharTwo.two_eq_zero (R := K))

/-- Lossless binary specialization, with arbitrary Laurent coefficients.
Each independent parameter changes a single alternating wedge. -/
theorem laurent_pinned (P : Type) [Nonempty P] (A : Matrix I I (LaurentSeries K))
    (u v : J → I → LaurentSeries K) (S : Finset J)
    (ha : A.IsSymm) (hd : ∀ i, A i i = 0) :
    (∃ z, ∀ x : P × (I → LaurentSeries K), pinned (family A u v S z) x = 0 ↔ x.2 = 0)
    ↔ ∃ b : J → Bool, ∀ x : P × (I → LaurentSeries K),
      pinned (family A u v S (fun j => if b j then 1 else 0)) x = 0 ↔ x.2 = 0 := by
  let _ : CharP (LaurentSeries K) 2 := charSeries
  have test (z : J → LaurentSeries K) :
      (∀ x : P × (I → LaurentSeries K), pinned (family A u v S z) x = 0 ↔ x.2 = 0) ↔
        (family A u v S z).det ≠ 0 := by
    rw [← pinned_pf P _ (familySym _ _ _ _ z ha) (familyDiag _ _ _ _ z hd),
      ← Matching.pf_sq _ (familySym _ _ _ _ z ha) (familyDiag _ _ _ _ z hd)]
    simp
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨b,hb⟩ := bits u v S A ha z ((test z).mp h)
    exact ⟨b,(test _).mpr hb⟩
  rintro ⟨b,h⟩
  exact ⟨_,h⟩

end

end Qdf
