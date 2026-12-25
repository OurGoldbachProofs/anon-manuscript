import AlgebraicLifting.CharTwo.Principal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer
open Matrix
abbrev Bit := ZMod 2
variable {ι : Type} {K : Type} [Field K]

def liftB {R : Type} [CommRing R] (f : Bit →+* R) (B : Matrix ι ι Bit) (t : R) :=
  Matrix.of fun i j => t * f (B i j) + (t + t^2) * f (B i i * B j j)

theorem liftSym (f : Bit →+* K) {B : Matrix ι ι Bit} (h : Bᵀ = B) (t : K) :
    (liftB f B t)ᵀ = liftB f B t := by
  ext i j
  simp only [liftB, transpose_apply, of_apply, mul_comm (B j j) (B i i),
    show B j i = B i j from congrArg (fun M => M i j) h]

theorem liftAdd [CharP K 2] (f : Bit →+* K) (B : Matrix ι ι Bit) (t u : K) :
    liftB f B (t+u) = liftB f B t + liftB f B u := by
  ext i j
  simp only [liftB, of_apply, Matrix.add_apply]
  grind

theorem bit_sq (x : Bit) : x^2 = x := by revert x; decide

theorem liftBit [CharP K 2] [Fintype ι] [DecidableEq ι] (f : Bit →+* K) (B : Matrix ι ι Bit) (b : Bit) :
    liftB f B (f b) = f.mapMatrix (b • B) := by
  ext i j
  simp [liftB, ← map_pow, CharTwo.add_self_eq_zero]

theorem liftPlane (f : Bit →+* K) (X : Matrix ι (Fin 2) Bit)
    (H : Matrix (Fin 2) (Fin 2) Bit) (h : Hᵀ = H) (t : K) :
    liftB f (X * H * Xᵀ) t = X.map f * liftB f H t * (X.map f)ᵀ := by
  have hs : H 1 0 = H 0 1 := congrArg (fun M => M 0 1) h
  have hd (i : ι) : (X * H * Xᵀ) i i = X i 0 * H 0 0 + X i 1 * H 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, hs]
    have ha := bit_sq (X i 0)
    have hb := bit_sq (X i 1)
    grind
  ext i j
  simp only [liftB, of_apply, hd]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, map_apply, of_apply,
    map_add, map_mul]
  ring

variable [CharP K 2]

theorem smallDet (f : Bit →+* K) (H : Matrix (Fin 2) (Fin 2) Bit) (h : Hᵀ = H)
    (T : Matrix (Fin 2) (Fin 2) K) (hs : Tᵀ = T) (t : K) :
    (1 + liftB f H t * T).det =
      1 + t^2 * (f (H 0 0) * T 0 0 + f (H 1 1) * T 1 1 + f H.det * T.det) := by
  have hi (a : Bit) : f a ^ 2 = f a := by rw [← map_pow, bit_sq]
  have hd : (liftB f H t).det = t^2 * f H.det := by
    have he : H 1 0 = H 0 1 := congrArg (fun M => M 0 1) h
    simp only [det_fin_two, liftB, of_apply, he, map_mul, map_sub]
    have ha := hi (H 0 0)
    have hb := hi (H 1 1)
    grind
  have expand (M : Matrix (Fin 2) (Fin 2) K) :
      (1 + M).det = 1 + M 0 0 + M 1 1 + M.det := by
    simp [det_fin_two]
    ring
  rw [expand, det_mul, hd]
  have hb : (liftB f H t) 1 0 = (liftB f H t) 0 1 :=
    congrArg (fun M => M 0 1) (liftSym f h t)
  have ht : T 1 0 = T 0 1 := congrArg (fun M => M 0 1) hs
  have diagval (i : Fin 2) : liftB f H t i i = t^2 * f (H i i) := by
    simp only [liftB, of_apply, ← sq, bit_sq]
    grind
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hb, ht, diagval]
  grind

variable [Fintype ι] [DecidableEq ι]

theorem detQuadratic (f : Bit →+* K) (A : Matrix ι ι K) (hA : Aᵀ = A) (ha : A.det ≠ 0)
    (B : Matrix ι ι Bit) (hB : Bᵀ = B) (hr : B.rank ≤ 2) :
    ∃ c : K, ∀ t, (A + liftB f B t).det = A.det + t^2 * c := by
  obtain ⟨X,H,h,rfl⟩ := plane B hB hr
  let Y := X.map f
  let T := Yᵀ * A⁻¹ * Y
  have hs : Tᵀ = T := by
    unfold T
    rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hA, transpose_transpose,
      Matrix.mul_assoc]
  refine ⟨A.det * (f (H 0 0) * T 0 0 + f (H 1 1) * T 1 1 + f H.det * T.det), fun t => ?_⟩
  rw [liftPlane f X H h, Matrix.mul_assoc, det_add_mul _ _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.mul_assoc (liftB f H t), Matrix.mul_assoc (liftB f H t), smallDet f H h T hs]
  ring

theorem detAffine (f : Bit →+* K) (A : Matrix ι ι K) (hA : Aᵀ = A)
    (B : Matrix ι ι Bit) (hB : Bᵀ = B) (hr : B.rank ≤ 2) (z : K) :
    (A + liftB f B z).det = (1+z^2) * A.det + z^2 * (A + liftB f B 1).det := by
  by_cases hp : ∃ u : K, (A + liftB f B u).det ≠ 0
  · obtain ⟨u,hu⟩ := hp
    obtain ⟨c,hc⟩ := detQuadratic f _ (by rw [transpose_add,hA,liftSym f hB]) hu B hB hr
    have h (t : K) : (A + liftB f B t).det = (A + liftB f B u).det + (u+t)^2 * c := by
      rw [← hc, add_assoc, ← liftAdd, ← add_assoc u u, CharTwo.add_self_eq_zero, zero_add]
    have h0 := h 0
    rw [show liftB f B 0 = 0 by ext; simp [liftB], add_zero] at h0
    rw [h z, h 1, h0]
    grind
  · push Not at hp
    have ha := hp 0
    rw [show liftB f B 0 = 0 by ext; simp [liftB], add_zero] at ha
    simp [hp, ha]

end AlgebraicLifting.CharTwo.Transfer
