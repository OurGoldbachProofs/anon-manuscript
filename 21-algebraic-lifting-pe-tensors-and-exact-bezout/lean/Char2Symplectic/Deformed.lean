import Char2Symplectic.Branch
import Char2Symplectic.FrobeniusChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

noncomputable section
namespace Char2Symplectic.Laurent
open Matrix MvPolynomial Universal.Frequency Frobenius
variable {I J S K L : Type} [Field K] [Field L]

theorem mapDegree (f : K →+* L) (p : MvPolynomial J K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ h => le_totalDegree (support_map_subset f p h)

theorem mapEval (f : K →+* L) (x : J → K) (p : MvPolynomial J K) :
    eval (f ∘ x) (MvPolynomial.map f p) = f (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add,h,g]
  | mul_X _ _ h => simp [h]

theorem liftEval (g : PowerSeries K →+* L) (y : J → PowerSeries K)
    (p : MvPolynomial J K) :
    eval (g ∘ y) (MvPolynomial.map (g.comp PowerSeries.C) p) = g (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h ge => simp only [map_add,h,ge]
  | mul_X _ _ h => simp [h]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]

/-- All lifted residues solve the same equations over the Laurent field,
realized here as the fraction field of formal power series. -/
theorem countBranches {E : Type} [Field E] (g : PowerSeries K →+* E)
    (hg : Function.Injective g) (U : Matrix I I (MvPolynomial J K)) (b : J → I → MvPolynomial J K)
    (L : Matrix I I K) (hu : Uᵀ = U) (hl : Lᵀ = L)
    (hU : ∀ k i j, pderiv k (U i j) = 0) (hb : ∀ k j i, pderiv k (b j i) = 0)
    (D : ℕ) (du : ∀ i j, (U i j).totalDegree ≤ D) (db : ∀ j i, (b j i).totalDegree ≤ D)
    (x : S → J → K) (hi : Function.Injective x)
    (reg : ∀ s, ∃ H, H * (eval (x s)).mapMatrix U = 0 ∧
      ((eval (x s)).mapMatrix U + H * L).det ≠ 0)
    (base : ∀ s j, ∃ v, (eval (x s)).mapMatrix U *ᵥ v = eval (x s) ∘ b j ∧
      v ⬝ᵥ (eval (x s) ∘ b j) = x s j) :
    Fintype.card S ≤ max 1 ((Fintype.card I + 1) * D) ^ Fintype.card J := by
  choose y hy hn hw using fun s => branch U b L hu hl hU hb (x s) (reg s) (base s)
  let f := g.comp PowerSeries.C
  let V : Matrix I I (MvPolynomial J E) := Matrix.of fun i j =>
    MvPolynomial.map f (U i j) + C (g PowerSeries.X * f (L i j))
  let c (j : J) (i : I) := MvPolynomial.map f (b j i)
  have deg (i j : I) : (V i j).totalDegree ≤ D := by
    refine (totalDegree_add _ _).trans (max_le ((mapDegree f _).trans (du i j)) ?_)
    rw [totalDegree_C]; exact Nat.zero_le _
  have dv (k : J) (i j : I) : pderiv k (V i j) = 0 := by
    simp [V,pderiv_map,hU]
  have dc (k j : J) (i : I) : pderiv k (c j i) = 0 := by
    simp [c,pderiv_map,hb]
  let z (s : S) := g ∘ y s
  have hs (s : S) : (∀ j, eval (z s) (schur V c j) = 0) ∧
      (Matrix.of fun i j => eval (z s) (pderiv j (schur V c i))).det ≠ 0 := by
    have m : (eval (z s)).mapMatrix V = g.mapMatrix (seriesMatrix U L (y s)) := by
      apply Matrix.ext
      intro i j
      change eval (g ∘ y s) (MvPolynomial.map f (U i j) + C (g PowerSeries.X * f (L i j))) =
        g (aeval (y s) (U i j) + PowerSeries.X * PowerSeries.C (L i j))
      rw [map_add,eval_C,show f = _ from rfl,liftEval,map_add,map_mul]
      rfl
    have nn : ((eval (z s)).mapMatrix V).det ≠ 0 := by
      rw [m,← RingHom.map_det,map_ne_zero_iff _ hg]
      exact hn s
    refine ⟨?_,schurSimple V c _ dv dc nn⟩
    intro j
    have col : eval (z s) ∘ c j = g ∘ seriesColumn b (y s) j :=
      funext fun i => liftEval g (y s) (b j i)
    obtain ⟨v,hv,ve⟩ := hw s j
    have mv : (eval (z s)).mapMatrix V *ᵥ (g ∘ v) = eval (z s) ∘ c j := by
      rw [m,col]
      funext i
      exact (g.map_mulVec (seriesMatrix U L (y s)) v i).symm.trans (congrArg g (congrFun hv i))
    have dot : (g ∘ v) ⬝ᵥ (eval (z s) ∘ c j) = z s j := by
      rw [col,← RingHom.map_dotProduct,ve]
      rfl
    rw [evalSchur,cramer_eq_adjugate_mulVec,← mv,mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,smul_dotProduct,mv,dot,smul_eq_mul,mul_comm,sub_self]
  have inj : Function.Injective z := by
    intro a b h
    apply hi
    funext i
    rw [← hy a,← hy b,show y a i = y b i from hg (congrFun h i)]
  have hsd : ∀ j, (schur V c j).totalDegree ≤ max 1 ((Fintype.card I + 1) * D) := by
    intro j
    by_cases hD : 1 ≤ D
    · exact (schurDegree V c hD deg (fun j i => (mapDegree f _).trans (db j i)) j).trans
        (le_max_right _ _)
    · have hD0 : D = 0 := by omega
      subst hD0
      have hv0 : ∀ i j, (V i j).totalDegree = 0 := fun i j => Nat.le_zero.mp (deg i j)
      have hc0 : ∀ j i, (c j i).totalDegree = 0 := fun j i =>
        Nat.le_zero.mp ((mapDegree f _).trans (db j i))
      rw [schur]
      apply (totalDegree_sub _ _).trans
      apply max_le
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X]
        have hd0 : V.det.totalDegree ≤ 0 := by
          simpa using Transfer.detTotal V (fun i j => (hv0 i j).le)
        omega
      · apply totalDegree_finsetSum_le
        intro i _
        apply (totalDegree_mul _ _).trans
        rw [cramer_apply]
        have hcd : (V.updateCol i (c j)).det.totalDegree ≤ Fintype.card I * 0 :=
          Transfer.detTotal (V.updateCol i (c j)) fun a c' => by
            rw [Matrix.updateCol_apply]; split
            · exact (hc0 j a).le
            · exact (hv0 a c').le
        have := hc0 j i
        omega
  have hh := exactBezout (schur V c) (fun _ => max 1 ((Fintype.card I + 1) * D)) hsd
  let hfin : Finite (SimpleZeros (schur V c)) := hh.1
  let emb : S → SimpleZeros (schur V c) := fun s => ⟨_,hs s⟩
  have he := Nat.card_le_card_of_injective emb (fun _ _ h => inj (congrArg Subtype.val h))
  simpa only [Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card] using he.trans hh.2

end Char2Symplectic.Laurent
