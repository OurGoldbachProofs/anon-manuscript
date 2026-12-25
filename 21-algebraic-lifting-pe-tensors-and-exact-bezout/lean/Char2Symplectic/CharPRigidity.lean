import Char2Symplectic.FrobeniusChart
import Char2Symplectic.Transfer.Costs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Frobenius
open Transfer (substDegree principal minor_le mergeCosts manyValues degreesFit)
open Matrix MvPolynomial Universal.Frequency
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

structure Family (ι K : Type) [Field K] (D : ℕ) where
  M : Matrix ι ι (MvPolynomial ι K)
  symm : Mᵀ = M
  diag : ∀ i, M i i = X i
  deg : ∀ i j, i ≠ j → (M i j).totalDegree ≤ D

  p : ℕ
  charP : CharP K p
  powered : ∀ i j, i ≠ j → ∃ f : MvPolynomial ι K,
    M i j = bind₁ (fun k => X k ^ p) f

namespace Family
variable {D : ℕ} (A : Family ι K D)

def val (x : ι → K) := (eval x).mapMatrix A.M

theorem symmetric (x : ι → K) : (A.val x)ᵀ = A.val x := congrArg (eval x).mapMatrix A.symm

@[simp] theorem diagonal (x : ι → K) (j : ι) : A.val x j j = x j := by
  simp [val, A.diag]

def pivot (P : Finset ι) (x : ι → K) := (A.val x).submatrix (Subtype.val : ↥P → ι) (Subtype.val : ↥P → ι)

def BasisAt (P : Finset ι) (x : ι → K) :=
  P.card = (A.val x).rank ∧ (A.pivot P x).det ≠ 0

abbrev Free (P : Finset ι) := ↥(Pᶜ : Finset ι)

def freeze (P : Finset ι) (y : ↥P → K) (i : ι) : MvPolynomial (Free P) K :=
  if h : i ∈ P then C (y ⟨i,h⟩) else X ⟨i,Finset.mem_compl.mpr h⟩

def tail (P : Finset ι) (x : ι → K) (i : Free P) := x i

theorem specialize (P : Finset ι) (y : ↥P → K) (x : ι → K)
    (hx : ∀ i : ↥P, x i = y i) (p : MvPolynomial ι K) :
    eval (tail P x) (bind₁ (freeze P y) p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ha hb => simp [ha,hb]
  | mul_X p i ih =>
    simp only [map_mul, ih, bind₁_X_right, eval_X, freeze]
    split
    · next h => rw [eval_C, ← hx ⟨i,h⟩]
    · rw [eval_X]; rfl


theorem exactFiber {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (P : Finset ι) (y : ↥P → K) (hy : ∀ s, ∀ i : ↥P, g s i = y i)
    (hp : ∀ s, A.BasisAt P (g s)) (hd : 1 ≤ D) :
    Fintype.card S ≤ ((P.card+1)*D+1) ^ (Fintype.card ι - P.card) := by
  let F := bind₁ (freeze P y)
  let U := Matrix.of fun (i j : ↥P) => F (A.M i j)
  let b := fun (j : Free P) (i : ↥P) => F (A.M i j)
  have hz (i j : ι) (h : i ≠ j) (k : Free P) : pderiv k (F (A.M i j)) = 0 := by
    let := A.charP
    obtain ⟨f,hf⟩ := A.powered i j h
    rw [hf]
    exact quiet (freeze P y) f k
  have hu (k : Free P) (i j : ↥P) : pderiv k (U i j) = 0 := by
    by_cases h : i.val = j.val
    · simp [U,F,h,A.diag,freeze,j.property]
    exact hz i j h k
  have hb' (k j : Free P) (i : ↥P) : pderiv k (b j i) = 0 :=
    hz i j (fun h => (Finset.mem_compl.mp j.property) (h ▸ i.property)) k
  have hdeg (i j : ι) : (F (A.M i j)).totalDegree ≤ D := by
    refine (substDegree _ ?_ _).trans ?_
    · intro k
      unfold freeze
      split <;> simp
    · by_cases h : i = j
      · subst j
        rwa [A.diag,totalDegree_X]
      · exact A.deg i j h
  have hs (s : S) :
      (∀ j, eval (tail P (g s)) (schur U b j) = 0) ∧
      (Matrix.of fun i j => eval (tail P (g s)) (pderiv j (schur U b i))).det ≠ 0 := by
    have he : (eval (tail P (g s))).mapMatrix U = A.pivot P (g s) := by
      ext i j
      exact specialize P y _ (hy s) _
    have hb (j : Free P) : eval (tail P (g s)) ∘ b j =
        fun i : ↥P => A.val (g s) i j := funext fun i => specialize P y _ (hy s) _
    refine ⟨?_, schurSimple U b _ hu hb' (by rw [he]; exact (hp s).2)⟩
    intro j
    rw [evalSchur,he,hb]
    have hc := cramerRelation (A.val (g s)) (Subtype.val : ↥P → ι)
      (A.symmetric _) (hp s).2 (by rw [Fintype.card_coe,(hp s).1]) j
    rw [A.diagonal] at hc
    exact hc
  have hin : Function.Injective (tail P ∘ g) := by
    intro a b he
    apply hg
    funext i
    by_cases h : i ∈ P
    · exact (hy a ⟨i,h⟩).trans (hy b ⟨i,h⟩).symm
    · exact congrFun he (⟨i,Finset.mem_compl.mpr h⟩ : Free P)
  have hh := exactBezout (schur U b) (fun _ => (P.card+1)*D)
    (by simpa only [Fintype.card_coe] using schurDegree U b hd (fun i j => hdeg i j) (fun j i => hdeg i j))
  let hfin : Finite (SimpleZeros (schur U b)) := hh.1
  let emb : S → SimpleZeros (schur U b) := fun s => ⟨_,hs s⟩
  have he := Nat.card_le_card_of_injective emb (fun _ _ h => hin (congrArg Subtype.val h))
  have ht := he.trans hh.2
  simp only [Finset.prod_const,Finset.card_univ,Free,Fintype.card_coe,Finset.card_compl,
    Nat.card_eq_fintype_card] at ht
  exact ht.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

variable {P Q : Finset ι} {x y : ι → K}

theorem constantOff (hd : D = 0) {i j : ι} (hne : i ≠ j) :
    A.val x i j = A.val y i j := by
  have h := totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero ((A.deg i j hne).trans hd.le))
  change eval x (A.M i j) = eval y (A.M i j)
  rw [h,eval_C,eval_C]

theorem pivotFixed (hc : D = 0 ∨ P.card ≤ 1) (hq : Q ⊆ P)
    (he : ∀ i ∈ P, x i = y i) : A.pivot Q x = A.pivot Q y := by
  ext i j
  change A.val x i j = A.val y i j
  by_cases h : i.val = j.val
  · rw [h,A.diagonal,A.diagonal,he j (hq j.property)]
  rcases hc with hd | hp
  · exact A.constantOff hd h
  exact (h (Finset.card_le_one.mp hp _ (hq i.property) _ (hq j.property))).elim

def Covered (P : Finset ι) (x : ι → K) := ∃ Q ⊆ P, A.BasisAt Q x

theorem rankMono (hc : D = 0 ∨ P.card ≤ 1) (hx : A.Covered P x)
    (he : ∀ i ∈ P, x i = y i) : (A.val x).rank ≤ (A.val y).rank := by
  obtain ⟨Q,hq,hr,hu⟩ := hx
  rw [A.pivotFixed hc hq he] at hu
  rw [← hr, ← Fintype.card_coe]
  exact minor_le (A.val y) (Subtype.val : ↥Q → ι) hu

theorem share (hc : D = 0 ∨ P.card ≤ 1) (hx : A.Covered P x) (hy : A.Covered P y)
    (he : ∀ i ∈ P, x i = y i) (hq : Q ⊆ P) (hb : A.BasisAt Q x) : A.BasisAt Q y := by
  have h := (A.rankMono hc hx he).antisymm (A.rankMono hc hy fun i hi => (he i hi).symm)
  exact ⟨hb.1.trans h, by rw [← A.pivotFixed hc hq he]; exact hb.2⟩


theorem uniqueOutside (hx : A.BasisAt Q x) (hy : A.BasisAt Q y)
    (he : A.pivot Q x = A.pivot Q y)
    (hb : ∀ i ∈ Q, ∀ j ∉ Q, A.val x i j = A.val y i j) :
    ∀ j ∉ Q, x j = y j := by
  intro j hj
  let e := (Subtype.val : ↥Q → ι)
  have h (z : ι → K) (hz : A.BasisAt Q z) :
      z j * (A.pivot Q z).det -
        (A.pivot Q z).cramer (fun k => A.val z (e k) j) ⬝ᵥ (fun k => A.val z (e k) j) = 0 := by
    have hc := cramerRelation _ e (A.symmetric z) hz.2
      (by rw [Fintype.card_coe, hz.1]) j
    rw [← A.diagonal z j]
    exact hc
  have hx' := h x hx
  rw [he, show (fun k => A.val x (e k) j) = (fun k => A.val y (e k) j) from
    funext fun k => hb _ k.property j hj] at hx'
  exact mul_right_cancel₀ hy.2 (sub_left_inj.mp (hx'.trans (h y hy).symm))

theorem fiber {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (P : Finset ι) (y : ↥P → K) (hy : ∀ s, ∀ i : ↥P, g s i = y i)
    (hp : ∀ s, A.Covered P (g s)) (hr : ∀ s, (A.val (g s)).rank = P.card ∨
      D = 0 ∨ P.card ≤ 1) :
    Fintype.card S ≤ ((P.card+1)*D+1) ^ (Fintype.card ι - P.card) := by
  have ht (s t : S) : ∀ i ∈ P, g s i = g t i := fun i hi =>
    (hy s ⟨i,hi⟩).trans (hy t ⟨i,hi⟩).symm
  by_cases h : D = 0 ∨ ∃ s, (A.val (g s)).rank ≠ P.card
  · have hc : D = 0 ∨ P.card ≤ 1 := by
      rcases h with hd | ⟨s,hs⟩
      · exact Or.inl hd
      exact (hr s).resolve_left hs
    have hsub : Subsingleton S := by
      constructor
      intro s t
      apply hg
      obtain ⟨Q,hq,hb⟩ := hp s
      have hb' := A.share hc (hp s) (hp t) (ht s t) hq hb
      funext j
      by_cases hj : j ∈ P
      · exact ht s t j hj
      refine A.uniqueOutside hb hb' (A.pivotFixed hc hq (ht s t)) ?_ j (fun hj' => hj (hq hj'))
      intro i hi k hk
      rcases h with hd | ⟨u,hu⟩
      · exact A.constantOff hd fun e => hk (e ▸ hi)
      have hle := A.rankMono hc (hp s) (ht s u)
      have hu' : (A.val (g u)).rank ≤ P.card := by
        obtain ⟨R,hr',he,_⟩ := hp u
        exact he ▸ Finset.card_le_card hr'
      have := Finset.card_pos.mpr (show Q.Nonempty from ⟨i,hi⟩)
      have := hb.1
      rcases hc with hd | hle'
      · exact A.constantOff hd fun e => hk (e ▸ hi)
      omega
    exact (Fintype.card_le_one_iff_subsingleton.mpr hsub).trans (by exact Nat.succ_le_of_lt (by positivity))
  push Not at h
  refine A.exactFiber g hg P y hy ?_ (by omega)
  intro s
  obtain ⟨Q,hq,hb⟩ := hp s
  rwa [← Finset.eq_of_subset_of_card_le hq ((hb.1.trans (h.2 s)).symm.le)]

variable [Fintype K]
theorem coverBound {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (r : ℕ) (hn : r ≤ Fintype.card ι)
    (hr : ∀ s, (A.val (g s)).rank ≤ r)
    (hc : ∀ s, (A.val (g s)).rank = r ∨ D = 0 ∨ r ≤ 1) :
    Fintype.card S ≤ (Fintype.card ι).choose r * Fintype.card K ^ r *
      ((r+1)*D+1) ^ (Fintype.card ι - r) := by
  classical
  let T := ↥(Finset.univ.powersetCard r : Finset (Finset ι))
  have sel (s : S) : ∃ P : T, A.Covered P (g s) := by
    obtain ⟨Q,hq,hb⟩ := principal _ (A.symmetric (g s))
    obtain ⟨P,hp,hu,he⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Q)
      (hq.le.trans (hr s)) (by simpa using hn)
    exact ⟨⟨P,Finset.mem_powersetCard.mpr ⟨hu,he⟩⟩,Q,hp,hq,hb⟩
  choose f hf using sel
  rw [mul_assoc]
  have he : Fintype.card T = (Fintype.card ι).choose r := by simp [T]
  rw [← he]
  apply countByFibers f
  intro P
  have hp : P.val.card = r := (Finset.mem_powersetCard.mp P.property).2
  let a := fun (s : {s // f s = P}) (i : ↥P.val) => g s i
  rw [show Fintype.card K ^ r = Fintype.card (↥P.val → K) by simp [hp]]
  apply countByFibers a
  intro y
  conv_rhs => rw [← hp]
  refine A.fiber (fun s : {s // a s = y} => g s.val.val)
    (hg.comp (Subtype.val_injective.comp Subtype.val_injective)) P.val y
    (fun s i => congrFun s.property i) ?_ ?_
  · intro s
    have := hf s.val.val
    rw [s.val.property] at this
    exact this
  · intro s
    rw [hp]
    exact hc _

theorem bound (r : ℕ) (hn : r ≤ Fintype.card ι) {S : Type} [Fintype S]
    (g : S → ι → K) (hg : Function.Injective g) (hr : ∀ s, (A.val (g s)).rank ≤ r) :
    Fintype.card S ≤ (Fintype.card ι).choose r * Fintype.card K ^ r *
      (2*r*D+1) ^ (Fintype.card ι - r) := by
  classical
  induction r generalizing S with
  | zero =>
    have hsub : Subsingleton S := by
      constructor
      intro s t
      apply hg
      have hb (i : S) : A.BasisAt ∅ (g i) := by
        obtain ⟨P,hp,he⟩ := principal _ (A.symmetric (g i))
        have heq := Finset.card_eq_zero.mp (hp.trans (Nat.eq_zero_of_le_zero (hr i)))
        subst P
        exact ⟨hp,he⟩
      funext j
      exact A.uniqueOutside (hb s) (hb t) (A.pivotFixed (Or.inr (by simp)) (Finset.Subset.refl ∅) (by simp)) (by simp) j (by simp)
    simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ k ih =>
    by_cases h : D = 0 ∨ k = 0
    · have he : (k+1+1)*D = 2*(k+1)*D := by rcases h with h|h <;> simp [h]
      rw [← he]
      exact A.coverBound g hg _ hn hr (fun _ => Or.inr (by omega))
    let n := Fintype.card ι
    let c := n - (k+1)
    let q := Fintype.card K
    let b := 2*(k+1)*D+1
    by_cases ht : q^c ≤ n.choose (k+1)*b^c
    · refine (Fintype.card_le_of_injective g hg).trans ?_
      rw [Fintype.card_fun]
      change q^n ≤ n.choose (k+1)*q^(k+1)*b^c
      conv_lhs => rw [show n = k+1+c from (Nat.add_sub_of_le hn).symm, pow_add]
      rw [mul_comm (n.choose _), mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    have hc : 0 < c := by
      by_contra! hz
      have he : n = k+1 := by unfold c at hz; unfold n at *; omega
      simp [Nat.eq_zero_of_le_zero hz,he] at ht
    let p (s : S) := (A.val (g s)).rank ≤ k
    have hl := ih (by omega) (fun s : {s // p s} => g s)
      (hg.comp Subtype.val_injective) (fun s => s.property)
    have hh := A.coverBound (fun s : {s // ¬p s} => g s) (hg.comp Subtype.val_injective)
      (k+1) hn (fun s => hr s) (fun s => Or.inl <|
        (hr s).antisymm (Nat.lt_of_not_ge s.property))
    have htot : Fintype.card S = Fintype.card {s // p s} + Fintype.card {s // ¬p s} := by
      rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
    rw [htot]
    refine (Nat.add_le_add hl hh).trans ?_
    rw [show Fintype.card ι-k = c+1 by unfold c n; omega]
    exact mergeCosts hn (rfl : c = n-(k+1)) (by positivity)
      (manyValues hn rfl hc (lt_of_not_ge ht)) (degreesFit (by omega) (by omega) hc)

/-- Includes every lower stratum. Only the off-diagonal entries have a degree limit. -/
theorem diagonalRigidity (r : ℕ) (hn : r ≤ Fintype.card ι) :
    Nat.card {x // (A.val x).rank ≤ r} ≤ (Fintype.card ι).choose r *
      (2*r*D+1) ^ (Fintype.card ι-r) * Fintype.card K ^ r := by
  classical
  rw [Nat.card_eq_fintype_card, mul_right_comm]
  exact A.bound r hn Subtype.val Subtype.val_injective (fun x => x.property)

end Family
end Char2Symplectic.Frobenius
