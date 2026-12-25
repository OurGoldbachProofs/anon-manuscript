import Char2Symplectic.Transfer.Fibers
import Char2Symplectic.Universal.Exact

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Border
open Matrix MvPolynomial Set Submodule Universal.Frequency Transfer
variable {ι μ K : Type} [Fintype ι] [Fintype μ] [Field K]

theorem basisRows (T : Matrix μ ι K) :
    ∃ P : Finset μ, P.card = T.rank ∧
      LinearIndependent K (T.row ∘ (Subtype.val : ↥P → μ)) ∧
      span K (range (T.row ∘ (Subtype.val : ↥P → μ))) = span K (range T.row) := by
  classical
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (v := T.row) (linearIndepOn_empty (R := K) (v := T.row)) (Set.empty_subset Set.univ)
  let P := s.toFinset
  have he : (P : Set μ) = s := Set.coe_toFinset _
  have hli : LinearIndependent K (T.row ∘ (Subtype.val : ↥P → μ)) := by
    change LinearIndepOn K T.row (P : Set μ)
    rwa [he]
  have hsp : span K (range (T.row ∘ (Subtype.val : ↥P → μ))) = span K (range T.row) := by
    rw [Set.range_comp, Subtype.range_coe, he]
    rw [Set.image_univ] at hs
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hs)
  refine ⟨P, ?_, hli, hsp⟩
  rw [rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli, Fintype.card_coe]

variable [DecidableEq ι] [DecidableEq μ] [CharP K 2] {D : ℕ} (A : Family ι K D)
  (L : Matrix μ ι (MvPolynomial ι K))

def block := fromBlocks A.M Lᵀ L 0

def lower (x : ι → K) := L.map (eval x)

def val (x : ι → K) := fromBlocks (A.val x) (lower L x)ᵀ (lower L x) 0

abbrev idx (P : Finset ι) (I : Finset μ) := Sum.map (Subtype.val : ↥P → ι) (Subtype.val : ↥I → μ)

omit [CharP K 2] in
theorem pivot (x : ι → K) (d s : ℕ) (h : (lower L x).rank = d)
    (ht : (val A L x).rank = 2*d+s) :
    ∃ (I : Finset μ) (P : Finset ι), I.card = d ∧ P.card = d+s ∧
      ((val A L x).submatrix (idx P I) (idx P I)).det ≠ 0 := by
  obtain ⟨I,hi,hl,_⟩ := basisRows (lower L x)
  have hh : (val A L x)ᵀ = val A L x := by simp [val,fromBlocks_transpose,A.symmetric]
  obtain ⟨P,hli,hsp⟩ := Pencil.extendLower (A.val x) (lower L x)
    (Subtype.val : ↥I → μ) Subtype.val_injective hl (by rw [Fintype.card_coe,hi])
  refine ⟨I,P,hi.trans h,?_,Pencil.principal_of_basis _ hh _ hli hsp⟩
  have he : (val A L x).rank = Fintype.card (↥P ⊕ ↥I) := by
    rw [val,rank_eq_finrank_span_row,← hsp]
    exact finrank_span_eq_card hli
  simp only [ht,Fintype.card_sum,Fintype.card_coe] at he
  omega

open Transfer.Family (freeze specialize tail Free)

theorem fixed {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (P : Finset ι) (I : Finset μ) (y : ↥P → K) (hy : ∀ s, ∀ i : ↥P, g s i = y i)
    (hp : ∀ s, ((val A L (g s)).submatrix (idx P I) (idx P I)).det ≠ 0)
    (hr : ∀ s, (val A L (g s)).rank = P.card + I.card)
    (hd : 1 ≤ D) (hl : ∀ i j, (L i j).totalDegree ≤ D) :
    Fintype.card S ≤ ((P.card+I.card+1)*D) ^ (Fintype.card ι - P.card) := by
  let F := bind₁ (freeze P y)
  let e := idx P I
  let U := Matrix.of fun (i j : ↥P ⊕ ↥I) => F (block A L (e i) (e j))
  let b := fun (j : Free P) (i : ↥P ⊕ ↥I) => F (block A L (e i) (Sum.inl j))
  let w := Sum.elim y (0 : ↥I → K)
  have ht : (block A L)ᵀ = block A L := by simp [block,fromBlocks_transpose,A.symm]
  have hu : Uᵀ = U := by
    apply Matrix.ext
    intro i j
    exact congrArg F (congrArg (fun M => M (e i) (e j)) ht)
  have hw (i) : U i i = C (w i) := by
    cases i with
    | inl i => simp [U,e,idx,block,F,A.diag,freeze,i.property,w]
    | inr i => simp [U,e,idx,block,w]
  have hdeg (i j : ι ⊕ μ) : (F (block A L i j)).totalDegree ≤ D := by
    refine (substDegree _ ?_ _).trans ?_
    · intro k
      unfold freeze
      split <;> simp
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (A.M i j).totalDegree ≤ D
        by_cases h : i = j
        · subst j; rwa [A.diag,totalDegree_X]
        exact A.deg i j h
      | inr j => exact hl j i
    | inr i =>
      cases j with
      | inl j => exact hl i j
      | inr j => simp [block]
  have hs (s : S) : (∀ j, eval (tail P (g s)) (schur U b j) = 0) ∧
      (Matrix.of fun i j => eval (tail P (g s)) (pderiv j (schur U b i))).det ≠ 0 := by
    let T := val A L (g s)
    have ev (i j) : eval (tail P (g s)) (F (block A L i j)) = T i j := by
      rw [show F = _ from rfl,specialize P y _ (hy s)]
      cases i <;> cases j <;> simp [block,T,val,Family.val,lower]
    have he : (eval (tail P (g s))).mapMatrix U = T.submatrix e e := by
      ext i j; exact ev _ _
    have hb (j : Free P) : eval (tail P (g s)) ∘ b j =
        fun i => T (e i) (Sum.inl j) := funext fun i => ev _ _
    refine schurSimple U b w hu hw _ (by rw [he]; exact hp s) ?_
    intro j
    have hv : w = fun i => T (e i) (e i) := by
      funext i
      cases i <;> simp [w,T,val,e,idx,hy]
    rw [Chart.evalEquations,he,hb,hv]
    have ht' : Tᵀ = T := by simp [T,val,fromBlocks_transpose,A.symmetric]
    have hc := Chart.cramerRelation T e ht' (hp s) (by simp [T,hr]) (Sum.inl j)
    have hdiag : T (Sum.inl j) (Sum.inl j) = g s j := A.diagonal _ _
    rw [hdiag] at hc
    exact hc
  have hin : Function.Injective (tail P ∘ g) := by
    intro a b he
    apply hg
    funext i
    by_cases h : i ∈ P
    · exact (hy a ⟨i,h⟩).trans (hy b ⟨i,h⟩).symm
    exact congrFun he (⟨i,Finset.mem_compl.mpr h⟩ : Free P)
  have hh := exactBezout (schur U b) (fun _ => (P.card+I.card+1)*D) (by
    simpa only [Fintype.card_sum,Fintype.card_coe] using schurDegree U b hd (fun i j => hdeg _ _) (fun j i => hdeg _ _))
  let hfin : Finite (SimpleZeros (schur U b)) := hh.1
  let emb : S → SimpleZeros (schur U b) := fun s => ⟨_,hs s⟩
  have hle := Nat.card_le_card_of_injective emb (fun _ _ h => hin (congrArg Subtype.val h))
  simpa only [Finset.prod_const,Finset.card_univ,Free,Fintype.card_coe,Finset.card_compl,
    Nat.card_eq_fintype_card] using hle.trans hh.2

variable [Fintype K]
theorem stratum (d s : ℕ) (hd : 1 ≤ D) (hl : ∀ i j, (L i j).totalDegree ≤ D) :
    Nat.card {x // (lower L x).rank = d ∧ (val A L x).rank = 2*d+s} ≤
      (Fintype.card μ).choose d * (Fintype.card ι).choose (d+s) *
        Fintype.card K ^ (d+s) * ((2*d+s+1)*D) ^ (Fintype.card ι-(d+s)) := by
  classical
  let S := {x // (lower L x).rank = d ∧ (val A L x).rank = 2*d+s}
  let T := ↥(Finset.univ.powersetCard d : Finset (Finset μ)) ×
    ↥(Finset.univ.powersetCard (d+s) : Finset (Finset ι))
  have sel (x : S) : ∃ t : T, ((val A L x.val).submatrix (idx t.2.val t.1.val)
      (idx t.2.val t.1.val)).det ≠ 0 := by
    obtain ⟨I,P,hi,hp,he⟩ := pivot A L x.val d s x.property.1 x.property.2
    exact ⟨(⟨I,by simp [hi]⟩,⟨P,by simp [hp]⟩),he⟩
  choose f hf using sel
  have he : Fintype.card T = (Fintype.card μ).choose d * (Fintype.card ι).choose (d+s) := by simp [T]
  rw [Nat.card_eq_fintype_card,← he,mul_assoc]
  apply countByFibers f
  intro t
  have hp := (Finset.mem_powersetCard.mp t.2.property).2
  have hi := (Finset.mem_powersetCard.mp t.1.property).2
  let a := fun (x : {x // f x = t}) (i : ↥t.2.val) => x.val.val i
  rw [show Fintype.card K ^ (d+s) = Fintype.card (↥t.2.val → K) by simp [hp]]
  apply countByFibers a
  intro y
  conv_rhs => rw [show 2*d+s = t.2.val.card + t.1.val.card by omega,show Fintype.card ι - (d+s) = Fintype.card ι - t.2.val.card by rw [hp]]
  refine fixed A L (fun x : {x // a x = y} => x.val.val.val)
    (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    t.2.val t.1.val y (fun x i => congrFun x.property i) ?_ ?_ hd hl
  · intro x
    have h := hf x.val.val
    rw [x.val.property] at h
    exact h
  · intro x
    rw [x.val.val.property.2]; omega

end Char2Symplectic.Border
