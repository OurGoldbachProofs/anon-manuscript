import AlgebraicLifting.CharTwo.Fibers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer.Family
open Matrix MvPolynomial AlgebraicLifting.CharTwo.Frequency
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {D : ℕ}
    (A : Family ι K D) {P Q : Finset ι} {x y : ι → K}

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

variable [CharP K 2]
theorem uniqueOutside (hx : A.BasisAt Q x) (hy : A.BasisAt Q y)
    (he : A.pivot Q x = A.pivot Q y)
    (hb : ∀ i ∈ Q, ∀ j ∉ Q, A.val x i j = A.val y i j) :
    ∀ j ∉ Q, x j = y j := by
  intro j hj
  let e := (Subtype.val : ↥Q → ι)
  have h (z : ι → K) (hz : A.BasisAt Q z) :
      z j * (A.pivot Q z).det ^ 2 +
      ∑ i, A.pivot Q z i i * ((A.pivot Q z).cramer (fun k => A.val z (e k) j) i)^2 = 0 := by
    have hc := Chart.cramerRelation _ e (A.symmetric z) hz.2
      (by rw [Fintype.card_coe, hz.1]) j
    rw [← A.diagonal z j]
    exact hc
  have hx' := h x hx
  rw [he, show (fun k => A.val x (e k) j) = (fun k => A.val y (e k) j) from
    funext fun k => hb _ k.property j hj] at hx'
  exact mul_right_cancel₀ (pow_ne_zero _ hy.2) (add_right_cancel (hx'.trans (h y hy).symm))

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

end AlgebraicLifting.CharTwo.Transfer.Family
