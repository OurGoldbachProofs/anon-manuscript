import Char2Symplectic.SeriesSolve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Laurent
open Matrix PowerSeries Universal.Frequency
open MvPolynomial (aeval eval pderiv)
variable {I J K : Type} [Field K] [Fintype J] [DecidableEq J]

theorem extraOrder (x : J → K) (p : MvPolynomial J K) (hp : ∀ j, pderiv j p = 0)
    (y z : J → PowerSeries K) (hy : ∀ j, constantCoeff (y j) = x j)
    (n : ℕ) (hd : ∀ j, X^(n+1) ∣ z j - y j) :
    X^(n+1+1) ∣ aeval z p - aeval y p := by
  choose v hv using hd
  obtain ⟨w,hw,hc⟩ := series_increment (v := v) hy
    (by simp : constantCoeff ((X : PowerSeries K) ^ (n+1)) = 0) hv p
  rw [hw,pow_succ _ (n+1)]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp [hc,hp]))

theorem startsQuadratic (x : J → K) (p : MvPolynomial J K) (hp : ∀ j, pderiv j p = 0)
    (y : J → PowerSeries K) (hy : ∀ j, constantCoeff (y j) = x j) :
    X^2 ∣ aeval y p - C (eval x p) := by
  have h : aeval (C ∘ x) p = C (eval x p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C => simp
    | add _ _ h g => simp only [map_add,h,g]
    | mul_X _ _ h => simp [h]
  rw [← h]
  exact extraOrder x p hp _ _ (fun i => constantCoeff_C _) 0
    (fun j => by simp [X_dvd_iff,hy])

variable [Fintype I] [DecidableEq I]

def seriesMatrix (U : Matrix I I (MvPolynomial J K)) (L : Matrix I I K)
    (y : J → PowerSeries K) := (aeval y).toRingHom.mapMatrix U +
      (X : PowerSeries K) • C.mapMatrix L

def seriesColumn (b : J → I → MvPolynomial J K) (y : J → PowerSeries K) (j : J) :=
  aeval y ∘ b j

/-- Integral solutions throughout the residue class. Symmetry makes
the scalar Schur values contract there. -/
theorem branch (U : Matrix I I (MvPolynomial J K)) (b : J → I → MvPolynomial J K)
    (L : Matrix I I K) (hu : Uᵀ = U) (hl : Lᵀ = L)
    (hU : ∀ k i j, pderiv k (U i j) = 0) (hb : ∀ k j i, pderiv k (b j i) = 0)
    (x : J → K)
    (reg : ∃ H, H * (eval x).mapMatrix U = 0 ∧
      ((eval x).mapMatrix U + H * L).det ≠ 0)
    (base : ∀ j, ∃ v, (eval x).mapMatrix U *ᵥ v = eval x ∘ b j ∧
      v ⬝ᵥ (eval x ∘ b j) = x j) :
    ∃ y : J → PowerSeries K, (∀ j, constantCoeff (y j) = x j) ∧
      (seriesMatrix U L y).det ≠ 0 ∧ ∀ j, ∃ v, seriesMatrix U L y *ᵥ v = seriesColumn b y j ∧
        v ⬝ᵥ seriesColumn b y j = y j := by
  let T := {y : J → PowerSeries K // ∀ j, constantCoeff (y j) = x j}
  let A (y : T) := seriesMatrix U L y.val
  let B (y : T) := seriesColumn b y.val
  let W := (eval x).mapMatrix U
  obtain ⟨H,h0,h1⟩ := reg
  have hs (y : T) : (A y)ᵀ = A y := by
    unfold A seriesMatrix
    rw [transpose_add,transpose_smul]
    exact congrArg₂ (· + ·) (congrArg (aeval y.val).toRingHom.mapMatrix hu)
      (congrArg ((X : PowerSeries K) • ·) (congrArg C.mapMatrix hl))
  have step (y : T) (b₀ : I → K) (v : I → PowerSeries K) (hz : H *ᵥ b₀ = 0)
      (hv : ∀ i, X ∣ v i - C (b₀ i)) :
      (A y).det ≠ 0 ∧ ∃ w, A y *ᵥ w = v := by
    apply integralSolve W L H h0 h1 b₀ hz _ _ _ hv
    intro i j
    change X^2 ∣ aeval y.val (U i j) + X * C (L i j) -
      C (eval x (U i j)) - X * C (L i j)
    rw [add_sub_right_comm,add_sub_cancel_right]
    exact startsQuadratic x _ (fun k => hU k i j) _ y.property
  have nz (y : T) : (A y).det ≠ 0 :=
    (step y 0 0 (mulVec_zero _) fun _ => by simp).1
  have sols (y : T) (j : J) : ∃ w, A y *ᵥ w = B y j := by
    apply (step y (eval x ∘ b j) _ ?_ ?_).2
    · obtain ⟨v,hv,_⟩ := base j
      rw [← hv,mulVec_mulVec,h0,zero_mulVec]
    · intro i
      exact X_dvd_iff.mpr (by
        rw [map_sub,constantCoeff_C,sub_eq_zero]
        exact constant_aeval y.property _)
  choose w hw using sols
  have residue (y : T) (j : J) : constantCoeff (w y j ⬝ᵥ B y j) = x j := by
    obtain ⟨v,hv,he⟩ := base j
    have mv : W *ᵥ (constantCoeff ∘ w y j) = eval x ∘ b j := by
      have hm : (A y).map constantCoeff = W := by
        apply Matrix.ext
        intro i l
        change constantCoeff (aeval y.val (U i l) + X * C (L i l)) = eval x (U i l)
        rw [map_add,map_mul,constantCoeff_X,zero_mul,add_zero,constant_aeval y.property]
      funext i
      rw [← hm,← RingHom.map_mulVec,hw]
      exact constant_aeval y.property _
    have sym : Wᵀ = W := congrArg (eval x).mapMatrix hu
    have ev : constantCoeff (w y j ⬝ᵥ B y j) =
        (constantCoeff ∘ w y j) ⬝ᵥ (eval x ∘ b j) := by
      simp only [dotProduct,map_sum,map_mul,B,seriesColumn,Function.comp_apply,
        constant_aeval y.property]
    change W *ᵥ v = _ at hv
    rw [ev,← he,← hv,dotProduct_mulVec,← mulVec_transpose,sym,mv,hv,dotProduct_comm]
  let f : T → T := fun y => ⟨fun j => w y j ⬝ᵥ B y j,residue y⟩
  have hc (n : ℕ) (y z : T) (h : ∀ j, X^(n+1) ∣ y.val j - z.val j) (j : J) :
      X^(n+1+1) ∣ (f y).val j - (f z).val j := by
    apply compareValues _ _ _ _ _ _ (hw y j) (hw z j) (hs y)
    · intro i l
      unfold A seriesMatrix
      rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_right_eq_sub]
      exact extraOrder x _ (fun k => hU k i l) _ _ z.property n h
    · exact fun i => extraOrder x _ (fun k => hb k j i) _ _ z.property n h
  obtain ⟨y,hy⟩ := contract x f hc
  exact ⟨y.val,y.property,nz y,fun j => ⟨w y j,hw y j,congrFun (congrArg Subtype.val hy) j⟩⟩

end Char2Symplectic.Laurent
