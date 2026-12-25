import Char2Symplectic.Deformed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Laurent
open Matrix MvPolynomial
variable {I J S K L : Type} [Field K] [Field L]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]

def Compatible (U : Matrix I I (MvPolynomial J K)) (b : J → I → MvPolynomial J K)
    (x : J → K) : Prop := ∀ j, ∃ v, (eval x).mapMatrix U *ᵥ v = eval x ∘ b j ∧
      v ⬝ᵥ (eval x ∘ b j) = x j

theorem extend (f : K →+* L) (Λ : Matrix I I L) (hl : Λᵀ = Λ)
    (reg : ∀ A : Matrix I I K, Aᵀ = A → ∃ H, H * f.mapMatrix A = 0 ∧
      (f.mapMatrix A + H * Λ).det ≠ 0)
    (U : Matrix I I (MvPolynomial J K)) (b : J → I → MvPolynomial J K)
    (hu : Uᵀ = U) (hU : ∀ k i j, pderiv k (U i j) = 0)
    (hb : ∀ k j i, pderiv k (b j i) = 0)
    (D : ℕ) (du : ∀ i j, (U i j).totalDegree ≤ D) (db : ∀ j i, (b j i).totalDegree ≤ D)
    (x : S → J → K) (hi : Function.Injective x) (base : ∀ s, Compatible U b (x s)) :
    Fintype.card S ≤ max 1 ((Fintype.card I + 1) * D) ^ Fintype.card J := by
  let V := (MvPolynomial.map f).mapMatrix U
  let c := fun j => MvPolynomial.map f ∘ b j
  let y := fun s => f ∘ x s
  let E := FractionRing (PowerSeries L)
  have ev (s : S) : (eval (y s)).mapMatrix V = f.mapMatrix ((eval (x s)).mapMatrix U) := by
    apply Matrix.ext
    intro i j
    exact mapEval f (x s) (U i j)
  refine countBranches (algebraMap (PowerSeries L) E) (IsFractionRing.injective _ _)
    V c Λ (congrArg (MvPolynomial.map f).mapMatrix hu) hl ?_ ?_ D
    (fun i j => (mapDegree f (U i j)).trans (du i j))
    (fun j i => (mapDegree f (b j i)).trans (db j i)) y ?_ ?_ ?_
  · intro k i j
    change pderiv k (MvPolynomial.map f (U i j)) = 0
    rw [pderiv_map,hU,map_zero]
  · intro k j i
    simp [c,pderiv_map,hb]
  · exact fun _ _ h => hi (funext fun j => f.injective (congrFun h j))
  · intro s
    rw [ev]
    exact reg _ (congrArg (eval (x s)).mapMatrix hu)
  · intro s j
    obtain ⟨v,hv,he⟩ := base s j
    have ec : eval (y s) ∘ c j = f ∘ (eval (x s) ∘ b j) :=
      funext fun i => mapEval f (x s) (b j i)
    rw [ev,ec]
    refine ⟨f ∘ v,?_,?_⟩
    · funext i
      exact (f.map_mulVec ((eval (x s)).mapMatrix U) v i).symm.trans (congrArg f (congrFun hv i))
    · rw [← RingHom.map_dotProduct,he]; rfl

/-- The cost of one fiber does not depend on how many different ranks occur. -/
theorem oneFiber (U : Matrix I I (MvPolynomial J K)) (b : J → I → MvPolynomial J K)
    (hu : Uᵀ = U) (hU : ∀ k i j, pderiv k (U i j) = 0)
    (hb : ∀ k j i, pderiv k (b j i) = 0)
    (D : ℕ) (du : ∀ i j, (U i j).totalDegree ≤ D) (db : ∀ j i, (b j i).totalDegree ≤ D)
    (x : S → J → K) (hi : Function.Injective x) (base : ∀ s, Compatible U b (x s)) :
    Fintype.card S ≤ max 1 ((Fintype.card I + 1) * D) ^ Fintype.card J :=
  extend (includeBase I K) (weights I K) (diagonal_transpose _)
    generic U b hu hU hb D du db x hi base

end Char2Symplectic.Laurent
