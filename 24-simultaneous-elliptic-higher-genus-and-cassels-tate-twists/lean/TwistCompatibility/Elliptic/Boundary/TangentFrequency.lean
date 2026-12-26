import TwistCompatibility.Elliptic.Boundary.TangentJacobian
import TwistCompatibility.Upstream.Diagonal

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.Tangent
open Matrix Module
open MvPolynomial (C X eval)
open TwistCompatibility.Upstream.Frequency
variable {n m p v : ℕ}

section Phase
variable {R : Type} [CommRing R]
    (G : Matrix (Fin n) (Fin n) R) (L DP : Matrix (Fin p) (Fin n) R)
    (S : Matrix (Fin p) (Fin m) R) (DJ : Matrix (Fin m) (Fin n) R) (t : Fin n → R)

def upper := phase G t + Lᵀ * DP + (Lᵀ * DP)ᵀ

def lower := DJ + Sᵀ * DP

def cross {a : ℕ} (B : Matrix (Fin a) (Fin n) R) (w : Fin a → R) :=
  B * diagonal t + diagonal w * B

/-- The mixed part of the weighted local quadrics in the original coordinates. -/
def mixed {σ : Type} [Fintype σ] [DecidableEq σ]
    (W : Matrix σ σ R) (e z : σ → R) :=
  diagonal z * W + (diagonal z * W)ᵀ + diagonal (fun i => e i * z i)

theorem weighted {σ : Type} [Fintype σ] [DecidableEq σ]
    (W : Matrix σ σ R) (e z x y : σ → R) :
    (∑ i, z i * (x i * (W *ᵥ y) i + y i * (W *ᵥ x) i + e i * x i * y i)) =
      x ⬝ᵥ mixed W e z *ᵥ y := by
  rw [mixed,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,dotProduct_transpose_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec]
  simp only [dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal,mulVec_diagonal,mulVec_diagonal]
  ring

theorem phase_blocks (B : Matrix (Fin m) (Fin n) R) (w : Fin m → R) :
    mixed (fromBlocks G Bᵀ B 0) (Sum.elim 1 0) (Sum.elim t w) =
      fromBlocks (phase G t) (cross t B w)ᵀ (cross t B w) 0 := by
  ext (i|i) (j|j) <;> simp [mixed,phase,cross,diagonal_apply,diagonal_mul,mul_diagonal]
  ring

theorem upper_transpose : (upper G L DP t)ᵀ = upper G L DP t := by
  rw [upper,transpose_add,transpose_add,phaseSymmetric,transpose_transpose,add_right_comm]

/-- Substitute both affine pivot equations, retaining their constant terms. -/
theorem eliminate (x y : Fin n → R) (u v : Fin m → R) (a b : Fin p → R) :
    x ⬝ᵥ phase G t *ᵥ y + (L *ᵥ x + S *ᵥ u + a) ⬝ᵥ DP *ᵥ y +
      (L *ᵥ y + S *ᵥ v + b) ⬝ᵥ DP *ᵥ x + u ⬝ᵥ DJ *ᵥ y + v ⬝ᵥ DJ *ᵥ x =
    x ⬝ᵥ upper G L DP t *ᵥ y + u ⬝ᵥ lower DP S DJ *ᵥ y +
      v ⬝ᵥ lower DP S DJ *ᵥ x + a ⬝ᵥ DP *ᵥ y + b ⬝ᵥ DP *ᵥ x := by
  simp only [upper,lower,add_mulVec,dotProduct_add,add_dotProduct,
    dotProduct_transpose_mulVec,← mulVec_mulVec]
  simp only [dotProduct_comm (DP *ᵥ _)]
  abel

variable [CharP R 2]

theorem diagonal_upper (x : Fin n → R) :
    x ⬝ᵥ upper G L DP t *ᵥ x = ∑ i, t i * x i ^ 2 := by
  rw [upper,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,
    dotProduct_transpose_mulVec,add_assoc,CharTwo.add_self_eq_zero,add_zero,phaseDiagonal]

theorem diagonal_entry (i : Fin n) : upper G L DP t i i = t i := by
  simp only [upper,phase,Matrix.add_apply,transpose_apply,CharTwo.add_self_eq_zero,
    zero_add,diagonal_apply_eq,CharTwo.add_cancel_right]

def compressed (Z : Matrix (Fin n) (Fin v) R) := Zᵀ * upper G L DP t * Z

theorem diagonal_compressed (Z : Matrix (Fin n) (Fin v) R) (w : Fin v → R) :
    w ⬝ᵥ compressed G L DP t Z *ᵥ w = ∑ i, t i * (Z *ᵥ w) i ^ 2 := by
  rw [compressed,← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,
    dotProduct_comm,diagonal_upper]

omit [CharP R 2] in
theorem compressed_transpose (Z : Matrix (Fin n) (Fin v) R) :
    (compressed G L DP t Z)ᵀ = compressed G L DP t Z := by
  rw [compressed,transpose_mul,transpose_mul,transpose_transpose,upper_transpose,Matrix.mul_assoc]

end Phase

section Kernels
variable {K σ : Type} [Field K] [Fintype σ]

theorem retract (T : Matrix σ (Fin n) K) :
    ∃ U : Matrix (Fin n) σ K, ∀ x, T *ᵥ U *ᵥ T *ᵥ x = T *ᵥ x := by
  classical
  let f := T.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨U,hU⟩ := LinearMap.exists_extend g
  refine ⟨LinearMap.toMatrix' U,fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  let y := f.rangeRestrict x
  have he : U (T *ᵥ x) = g y := LinearMap.congr_fun hU y
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg y)

theorem basis_matrix (W : Submodule K (Fin n → K)) :
    ∃ P : Matrix (Fin n) (Fin (finrank K W)) K,
      Function.Injective P.mulVec ∧ LinearMap.range P.mulVecLin = W := by
  let b := Module.finBasis K W
  let P : Matrix (Fin n) (Fin (finrank K W)) K := Matrix.of fun i j => (b j).val i
  have e : P.col = W.subtype ∘ b := rfl
  refine ⟨P,?_,?_⟩
  · rw [mulVec_injective_iff,e]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  · rw [range_mulVecLin,e,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,
      Submodule.range_subtype]

theorem transport (T T' : Matrix σ (Fin n) K) (U : Matrix (Fin n) σ K)
    (hu : ∀ x, T *ᵥ U *ᵥ T *ᵥ x = T *ᵥ x)
    (P : Matrix (Fin n) (Fin v) K) (inj : Function.Injective P.mulVec)
    (hp : LinearMap.range P.mulVecLin = LinearMap.ker T.mulVecLin)
    (hr : T'.rank = T.rank)
    (B : Matrix (Fin n) (Fin n) K) (hb : B = 1 + U * (T' - T)) (hd : B.det ≠ 0) :
    Function.Injective (B.adjugate * P).mulVec ∧
      LinearMap.range (B.adjugate * P).mulVecLin = LinearMap.ker T'.mulVecLin := by
  have hi : Function.Injective (B.adjugate * P).mulVec := by
    intro x y h
    have he := congrArg B.mulVec h
    rw [← mulVec_mulVec,← mulVec_mulVec y,mulVec_mulVec,mulVec_mulVec _ B,
      mul_adjugate,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at he
    exact inj (smul_right_injective _ hd he)
  refine ⟨hi,(Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · intro x hx
    change T' *ᵥ x = 0 at hx
    have h : B *ᵥ x ∈ LinearMap.range P.mulVecLin := by
      rw [hp,LinearMap.mem_ker,mulVecLin_apply,hb,add_mulVec,one_mulVec,← mulVec_mulVec,
        sub_mulVec,hx,zero_sub,mulVec_neg,mulVec_add,mulVec_neg,hu,add_neg_cancel]
    obtain ⟨u,hu'⟩ := h
    change P *ᵥ u = _ at hu'
    refine ⟨B.det⁻¹ • u,?_⟩
    rw [mulVecLin_apply,mulVec_smul,← mulVec_mulVec,hu',mulVec_mulVec,adjugate_mul,smul_mulVec,
      one_mulVec,inv_smul_smul₀ hd]
  · have a := T.mulVecLin.finrank_range_add_finrank_ker
    have b := T'.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.finrank_range_of_inj (f := (B.adjugate * P).mulVecLin) hi,
      ← LinearMap.finrank_range_of_inj (f := P.mulVecLin) inj,hp]
    exact Nat.add_left_cancel ((congrArg (· + _) hr.symm).trans (b.trans a.symm))

omit [Fintype σ] in
theorem constants {α β : Type} (P : Matrix α β K) (t : Fin n → K) :
    (P.map C).map (eval t) = P := by ext; simp

/-- A moving polynomial basis on a principal open subset of a rank
stratum. The adjugate clears the denominator with no change of kernel. -/
theorem kernel_chart (T : Matrix σ (Fin n) (Poly K n)) (t : Fin n → K) :
    let v := finrank K (LinearMap.ker (T.map (eval t)).mulVecLin)
    ∃ (Z : Matrix (Fin n) (Fin v) (Poly K n)) (Δ : Poly K n), eval t Δ ≠ 0 ∧
      ∀ s, eval s Δ ≠ 0 → (T.map (eval s)).rank = (T.map (eval t)).rank →
        Function.Injective (Z.map (eval s)).mulVec ∧
        LinearMap.range (Z.map (eval s)).mulVecLin = LinearMap.ker (T.map (eval s)).mulVecLin := by
  let A := T.map (eval t)
  obtain ⟨U,hU⟩ := retract A
  obtain ⟨P,hi,hp⟩ := basis_matrix (LinearMap.ker A.mulVecLin)
  let B : Matrix (Fin n) (Fin n) (Poly K n) := 1 + U.map (C : K →+* Poly K n) * (T - A.map C)
  have evalB (s : Fin n → K) : B.map (eval s) = 1 + U * (T.map (eval s) - A) := by
    rw [show B = 1 + _ from rfl,Matrix.map_add _ (map_add _),Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul,Matrix.map_sub _ (map_sub _),constants,constants]
  let Z : Matrix (Fin n) (Fin (finrank K (LinearMap.ker A.mulVecLin))) (Poly K n) :=
    B.adjugate * P.map (C : K →+* Poly K n)
  refine ⟨Z,B.det,?_,?_⟩
  · rw [RingHom.map_det,RingHom.mapMatrix_apply,evalB,show T.map (eval t) = A from rfl,
      sub_self,Matrix.mul_zero,add_zero,det_one]
    exact one_ne_zero
  · intro s hd hr
    rw [RingHom.map_det,RingHom.mapMatrix_apply] at hd
    have he : B.adjugate.map (eval s) = (B.map (eval s)).adjugate := (eval s).map_adjugate B
    unfold Z
    rw [Matrix.map_mul,he,constants]
    exact transport A _ U hU P hi hp hr _ (evalB s) hd

end Kernels

section Frequency
variable {K : Type} [Field K] [CharP K 2] {a : ℕ}

def restrictedRank (Y : Matrix (Fin a) (Fin n) K) (D : Matrix (Fin m) (Fin n) K) :=
  finrank K ((LinearMap.ker Y.mulVecLin).map D.mulVecLin)

omit [CharP K 2] in
theorem kernel_dimension (Y : Matrix (Fin a) (Fin n) K) (D : Matrix (Fin m) (Fin n) K) :
    finrank K (LinearMap.ker (fromRows Y D).mulVecLin) = n - Y.rank - restrictedRank Y D := by
  have h : LinearMap.ker (fromRows Y D).mulVecLin =
      LinearMap.ker Y.mulVecLin ⊓ LinearMap.ker D.mulVecLin := by
    ext x
    constructor
    · intro hx
      exact ⟨funext fun i => congrFun (LinearMap.mem_ker.mp hx) (.inl i),
        funext fun i => congrFun (LinearMap.mem_ker.mp hx) (.inr i)⟩
    · rintro ⟨hy,hd⟩
      apply LinearMap.mem_ker.mpr
      ext (i|i)
      · exact congrFun (LinearMap.mem_ker.mp hy) i
      · exact congrFun (LinearMap.mem_ker.mp hd) i
  have g := Genus2.restrictedRank D.mulVecLin (LinearMap.ker Y.mulVecLin)
  have q := Y.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at q
  rw [h,restrictedRank,rank]
  omega

/-- Here γ is the rank of the upper constraints Y, d₁ the rank of the
lower equations restricted to their kernel, and r₁ the rank of the
compressed phase. The Jacobian rows are genuine polynomial minors. -/
theorem frequency_chart (G : Matrix (Fin n) (Fin n) (Poly K n))
    (L DP : Matrix (Fin p) (Fin n) (Poly K n))
    (S : Matrix (Fin p) (Fin m) (Poly K n)) (DJ : Matrix (Fin m) (Fin n) (Poly K n))
    (Y : Matrix (Fin a) (Fin n) K) (t : Fin n → K) :
    let D := lower DP S DJ
    let T := fromRows (Y.map C) D
    let γ := Y.rank
    let d₁ := restrictedRank Y (D.map (eval t))
    let v := finrank K (LinearMap.ker (T.map (eval t)).mulVecLin)
    ∃ (Z : Matrix (Fin n) (Fin v) (Poly K n)) (Δ : Poly K n), eval t Δ ≠ 0 ∧
      ∀ s, eval s Δ ≠ 0 → (T.map (eval s)).rank = (T.map (eval t)).rank →
        let A := compressed G L DP X Z
        let r₁ := (A.map (eval s)).rank
        Function.Injective (Z.map (eval s)).mulVec ∧
        LinearMap.range (Z.map (eval s)).mulVecLin = LinearMap.ker (T.map (eval s)).mulVecLin ∧
        n - γ - d₁ - r₁ ≤ (jacobian A s r₁).rank ∧
        ∀ dt, jacobian A s r₁ *ᵥ dt = 0 → ∀ u, A.map (eval s) *ᵥ u = 0 →
          ∑ i, dt i * (Z.map (eval s) *ᵥ u) i ^ 2 = 0 := by
  intro D T γ d₁ v
  have dim : v = n - γ - d₁ := by
    unfold v T
    rw [fromRows_map,constants,kernel_dimension]
  obtain ⟨Z,Δ,hΔ,h⟩ := kernel_chart T t
  refine ⟨Z,Δ,hΔ,?_⟩
  intro s hs hr A r₁
  obtain ⟨hi,hz⟩ := h s hs hr
  refine ⟨hi,hz,?_⟩
  rw [← dim]
  exact minors_differential A Z s (diagonal_compressed G L DP X Z) rfl
    (compressed_transpose G L DP X Z) hi

end Frequency
end TwistCompatibility.Elliptic.Boundary.Tangent
