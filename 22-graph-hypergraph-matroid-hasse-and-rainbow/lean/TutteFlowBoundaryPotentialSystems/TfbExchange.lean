import TutteFlowBoundaryPotentialSystems.TfbForest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Packing

variable {V E : Type} {n : ℕ}

def Valid (G : Network V E) (F : Fin n → Finset E) : Prop :=
  (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∀ i, Forest G (F i)

def Free (F : Fin n → Finset E) (e : E) : Prop := ∀ i, e ∉ F i

def Best (G : Network V E) (F : Fin n → Finset E) : Prop :=
  Valid G F ∧ ∀ B : Fin n → Finset E, Valid G B → ∑ i, (B i).card ≤ ∑ i, (F i).card

theorem best_exists [Fintype E] (G : Network V E) (n : ℕ) :
    ∃ F : Fin n → Finset E, Best G F := by
  classical
  let S := Finset.univ.filter fun F : Fin n → Finset E => Valid G F
  have ne : S.Nonempty := by
    refine ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [Valid, Forest]
  obtain ⟨F,hf,best⟩ := Finset.exists_max_image S (fun F => ∑ i, (F i).card) ne
  exact ⟨F,(Finset.mem_filter.mp hf).2, fun B hb =>
    best B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩

variable [DecidableEq E]

theorem update_valid {G : Network V E} {F : Fin n → Finset E} (h : Valid G F)
    (i : Fin n) {e : E} (he : Free F e) (A : Finset E) (ha : A ⊆ insert e (F i))
    (forest : Forest G A) : Valid G (Function.update F i A) := by
  have hdis (k : Fin n) (ne : k ≠ i) : Disjoint A (F k) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    rcases Finset.mem_insert.mp (ha hj) with rfl | mem
    · exact he k hj'
    · exact Finset.disjoint_left.mp (h.1 i k (Ne.symm ne)) mem hj'
  constructor
  · intro j k jk
    by_cases ji : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne (Ne.symm jk)]
      exact hdis k jk.symm
    rw [Function.update_of_ne ji]
    by_cases ki : k = i
    · subst k
      rw [Function.update_self]
      exact (hdis j ji).symm
    rw [Function.update_of_ne ki]
    exact h.1 j k jk
  · intro j
    by_cases ji : j = i
    · subst j
      rw [Function.update_self]
      exact forest
    rw [Function.update_of_ne ji]
    exact h.2 j

/-- States reachable by single-colour exchanges which preserve the maximum. -/
inductive Reach (G : Network V E) (F : Fin n → Finset E) : (Fin n → Finset E) → Prop
  | start (h : Best G F) : Reach G F F
  | step (B : Fin n → Finset E) (prev : Reach G F B) (i : Fin n) (e : E)
      (free : Free B e) (A : Finset E) (sub : A ⊆ insert e (B i))
      (best : Best G (Function.update B i A)) : Reach G F (Function.update B i A)

def Movable (G : Network V E) (F : Fin n → Finset E) (j : E) : Prop :=
  ∃ B, Reach G F B ∧ Free B j

variable {G : Network V E} {F B : Fin n → Finset E}

theorem reach_best (h : Reach G F B) : Best G B := by
  cases h with
  | start h => exact h
  | step _ _ _ _ _ _ _ best => exact best

/-- A cut meeting a colour class in at most one edge, which if present is
never free in any reachable state. -/
def Safe (G : Network V E) (F : Fin n → Finset E) (d : V → ZMod 2) (A : Finset E) : Prop :=
  ∀ e ∈ A, diff G d e ≠ 0 →
    ¬ Movable G F e ∧ ∀ j ∈ A, j ≠ e → diff G d j = 0

theorem safe_free (h : Reach G F B) (i : Fin n) (d : V → ZMod 2)
    (safe : Safe G F d (B i)) (e : E) (free : Free B e) : diff G d e = 0 := by
  classical
  by_contra ne
  obtain ⟨valid,optimal⟩ := reach_best h
  by_cases z : ∀ j ∈ B i, diff G d j = 0
  · have larger := update_valid valid i free _ (Finset.Subset.refl _)
      (forest_insert G (B i) (valid.2 i) e d ne z)
    apply (optimal _ larger).not_gt
    apply Finset.sum_lt_sum
    · intro k _
      by_cases ki : k = i
      · subst k
        rw [Function.update_self, Finset.card_insert_of_notMem (free i)]
        omega
      rw [Function.update_of_ne ki]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [Function.update_self, Finset.card_insert_of_notMem (free i)]
      omega
  push Not at z
  obtain ⟨j,hj,nj⟩ := z
  obtain ⟨never,others⟩ := safe j hj nj
  let A := insert e ((B i).erase j)
  have sub : A ⊆ insert e (B i) :=
    Finset.insert_subset_insert e (Finset.erase_subset _ _)
  have forest : Forest G A := by
    refine forest_insert G _ (forest_subset G (valid.2 i) (Finset.erase_subset _ _)) e d ne ?_
    exact fun k hk => others k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
  have same : A.card = (B i).card := by
    have ne' : e ∉ (B i).erase j := fun m => free i (Finset.mem_erase.mp m).2
    have pos := Finset.card_pos.mpr ⟨j,hj⟩
    unfold A
    rw [Finset.card_insert_of_notMem ne', Finset.card_erase_of_mem hj]
    omega
  have best : Best G (Function.update B i A) := by
    refine ⟨update_valid valid i free A sub forest, fun C hc => (optimal C hc).trans_eq ?_⟩
    apply Finset.sum_congr rfl
    intro k _
    by_cases ki : k = i
    · subst k
      rw [Function.update_self, same]
    rw [Function.update_of_ne ki]
  apply never
  refine ⟨_, .step B h i e free A sub best, ?_⟩
  intro k
  by_cases ki : k = i
  · subst k
    have je : j ≠ e := fun eq => free i (eq ▸ hj)
    simp [A, je]
  rw [Function.update_of_ne ki]
  exact Finset.disjoint_left.mp (valid.1 i k (Ne.symm ki)) hj

theorem safe_transfer (h : Reach G F B) (i : Fin n) (d : V → ZMod 2)
    (safe : Safe G F d (F i)) : Safe G F d (B i) := by
  induction h with
  | start => exact safe
  | step C prev k e free A sub _ ih =>
    by_cases ik : i = k
    · subst k
      rw [Function.update_self]
      have zero := safe_free prev i d ih e free
      intro j hj nj
      have cj : j ∈ C i := (Finset.mem_insert.mp (sub hj)).resolve_left (by
        intro je
        exact nj (je.symm ▸ zero))
      refine ⟨(ih j cj nj).1, ?_⟩
      intro u hu ne
      rcases Finset.mem_insert.mp (sub hu) with rfl | cu
      · exact zero
      exact (ih j cj nj).2 u cu ne
    rw [Function.update_of_ne ik]
    exact ih

theorem safe_movable (i : Fin n) (d : V → ZMod 2) (safe : Safe G F d (F i))
    (j : E) (h : Movable G F j) : diff G d j = 0 := by
  obtain ⟨B,reach,free⟩ := h
  exact safe_free reach i d (safe_transfer reach i d safe) j free

/-- The partition into components of the edges that can become free.
Every cut avoiding them factors through this partition. -/
theorem movable_partition [Fintype V] (G : Network V E) (F : Fin n → Finset E) :
    ∃ (I : Type) (_ : Fintype I) (p : V → I), Function.Surjective p ∧
      (∀ j, Movable G F j → p (G.src j) = p (G.tgt j)) ∧
      ∀ d, (∀ j, Movable G F j → diff G d j = 0) → Fibrewise p d := by
  classical
  let W := {d : V → ZMod 2 // ∀ j, Movable G F j → diff G d j = 0}
  let label := fun v : V => fun d : W => d.val v
  let := Fintype.ofFinite (Set.range label)
  refine ⟨_, inferInstanceAs (Fintype (Set.range label)), Set.rangeFactorization label,
    Set.rangeFactorization_surjective, ?_, ?_⟩
  · intro j hj
    exact Subtype.ext (funext fun d => sub_eq_zero.mp (d.property j hj))
  · intro d hd x y he
    have eq : label x = label y := congrArg Subtype.val he
    exact congrFun eq ⟨d,hd⟩

theorem colour_bound [Nonempty V] {I : Type} [Fintype I] (p : V → I)
    (hp : Function.Surjective p)
    (internal : ∀ j, Movable G F j → p (G.src j) = p (G.tgt j))
    (factor : ∀ d, (∀ j, Movable G F j → diff G d j = 0) → Fibrewise p d)
    (h : Best G F) (i : Fin n) (K : Finset E) (sub : K ⊆ F i)
    (cross : ∀ e ∈ K, p (G.src e) ≠ p (G.tgt e)) :
    K.card + 1 ≤ Fintype.card I ∧ (K.card + 1 = Fintype.card I → Spans G (F i)) := by
  apply rank_bound G (F i) K sub p hp
  · intro e he
    obtain ⟨d,h₁,h₂⟩ := h.1.2 i e (sub he)
    refine ⟨d, factor _ (safe_movable i d ?_), h₁, fun j hj => h₂ j (sub hj)⟩
    intro j hj nj
    have eq : j = e := by
      by_contra ne
      exact nj (h₂ j hj ne)
    subst j
    exact ⟨fun mv => cross e he (internal e mv), h₂⟩
  · intro d hz
    exact factor _ (safe_movable i d fun j hj nj => False.elim (nj (hz j hj)))

end Packing

end Tfb
