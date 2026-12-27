import RotaLorentzianAndAbsorption.RlaFractional
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

noncomputable def completions (P : Finset (I × I)) : Finset (Finset (I × I)) := by
  classical
  exact Finset.univ.filter fun T => Common M Prod.fst T ∧ P ⊆ T

theorem completionMem (P T : Finset (I × I)) :
    T ∈ completions M P ↔ Common M Prod.fst T ∧ P ⊆ T := by
  classical
  simp [completions]

theorem freeCount (hm : Square M) (P : Finset (I × I)) (i : I) :
    Fintype.card I ≤ M.r P + ((row i).filter fun e => M.r P < M.r (insert e P)).card := by
  let X := (row i).filter fun e => ¬ M.r P < M.r (insert e P)
  have he := independentSubset M (show X ⊆ row i from Finset.filter_subset _ _)
    ((hm.2 i).trans (rowCard i).symm)
  have hh : ∀ e ∈ X, InSpan M P e := fun e hx =>
    le_antisymm (le_of_not_gt (Finset.mem_filter.mp hx).2) (M.mono (Finset.subset_insert e P))
  have hle := M.mono (show X ⊆ X ∪ P from Finset.subset_union_left)
  rw [spanRank M hh,he] at hle
  have hcard := Finset.card_filter_add_card_filter_not (s := row i)
    (fun e => M.r P < M.r (insert e P))
  rw [rowCard] at hcard
  unfold X at hle
  omega

theorem distinctChildren (P : Finset (I × I)) (i : I) {e f : I × I}
    (he : e ∈ row i) (hf : f ∈ row i) (hne : e ≠ f) :
    Disjoint (completions M (insert e P)) (completions M (insert f P)) := by
  refine Finset.disjoint_left.mpr ?_
  intro T h₁ h₂
  obtain ⟨ht,hsub⟩ := (completionMem M _ _).mp h₁
  have hs := ((completionMem M _ _).mp h₂).2
  have hc := ht.2.2 i
  rw [rowFibre] at hc
  have hlt : 1 < (row i ∩ T).card := Finset.one_lt_card.mpr
    ⟨e,Finset.mem_inter.mpr ⟨he,hsub (Finset.mem_insert_self _ _)⟩,
      f,Finset.mem_inter.mpr ⟨hf,hs (Finset.mem_insert_self _ _)⟩,hne⟩
  omega

theorem factorialCompletions (hm : Square M) (S : Finset I) (P : Finset (I × I))
    (hr : M.r P = P.card) (hc : P.card + S.card = Fintype.card I)
    (ht : ∀ j, (row j ∩ P).card = if j ∈ S then 0 else 1) :
    S.card.factorial ≤ (completions M P).card := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have h : P ∈ completions M P := by
      apply (completionMem M P P).mpr
      refine ⟨⟨hr,?_,fun j => ?_⟩,Finset.Subset.refl _⟩
      · simpa [hm.1] using hc
      rw [rowFibre]
      simpa using ht j
    exact Finset.card_pos.mpr ⟨P,h⟩
  | @insert i S hi ih =>
    let D := (row i).filter fun e => M.r P < M.r (insert e P)
    let F := fun e => completions M (insert e P)
    have hd : ∀ e ∈ D, e ∈ row i := fun _ he => (Finset.mem_filter.mp he).1
    have hsize : S.card+1 ≤ D.card := by
      have hfree : Fintype.card I ≤ M.r P + D.card := freeCount M hm P i
      rw [Finset.card_insert_of_notMem hi] at hc
      omega
    have hsub : D.biUnion F ⊆ completions M P := by
      intro T hT
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨ha,hb⟩ := (completionMem M (insert e P) T).mp he
      exact (completionMem M _ _).mpr ⟨ha,(Finset.subset_insert _ _).trans hb⟩
    have hdisj : (↑D : Set (I × I)).PairwiseDisjoint F :=
      fun _ he _ hf hne => distinctChildren M P i (hd _ he) (hd _ hf) hne
    apply le_trans _ (Finset.card_le_card hsub)
    rw [Finset.card_biUnion hdisj,Finset.card_insert_of_notMem hi,Nat.factorial_succ]
    refine (Nat.mul_le_mul_right S.card.factorial hsize).trans ?_
    rw [← Finset.sum_const_nat (s := D) (f := fun _ => S.card.factorial) (fun _ _ => rfl)]
    refine Finset.sum_le_sum fun e he => ?_
    have hlt := (Finset.mem_filter.mp he).2
    have hn : e ∉ P := by
      intro he'
      rw [Finset.insert_eq_of_mem he'] at hlt
      exact lt_irrefl _ hlt
    have hh := Finset.card_insert_of_notMem hn
    apply ih
    · have := rankStep M P e
      omega
    · rw [Finset.card_insert_of_notMem hi] at hc
      omega
    intro j
    have hj := ht j
    by_cases hji : j = i
    · subst j
      have heq : row i ∩ insert e P = insert e (row i ∩ P) := by
        ext y
        by_cases hy : y = e <;> simp [hy,hd e he]
      rw [heq,Finset.card_insert_of_notMem (by simp [hn])]
      simp [hi] at hj ⊢
      exact hj
    have he' : e ∉ row j := by
      have he₁ := hd e he
      rw [← rowFibre] at he₁ ⊢
      exact fun h => hji ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp he₁).2)
    have heq : row j ∩ insert e P = row j ∩ P := by
      ext y
      by_cases hy : y = e <;> simp [hy,he']
    rw [heq]
    simpa [hji] using hj

theorem factorialTransversals (hm : Square M) :
    (Fintype.card I).factorial ≤ (completions M ∅).card := by
  have h := M.bound ∅
  simp at h
  simpa using factorialCompletions M hm Finset.univ ∅ (by simp [h]) (by simp)
    (fun _ => by simp)

end RotaLorentzianAndAbsorption
