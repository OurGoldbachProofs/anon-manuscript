import Char2Symplectic.OddAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 512

noncomputable section
namespace Char2Symplectic.Critical
open Matrix PosOneInThreeSat

variable {F K : Type} [Field F] [Field K] {m c : ℕ}

def localRows (v : Port c) : Finset (Twelve × V c) :=
  {(Sum.inl (![0,2,4] v.1),v.2), (Sum.inl (![1,3,5] v.1),v.2)}

def outerRow (φ : Formula m c) (v : Port c) : V c ⊕ (Fin 4 × Fin c) :=
  ![Sum.inl v.2, Sum.inr (v.2.1.succ,v.2.2), Sum.inl ((step φ).symm v.2)] v.1

set_option maxHeartbeats 700000 in
theorem gateRows (w t : K) (v : Port c) (a b : Twelve × V c) (ha : a ∉ localRows v) :
    gates w t (Pi.single v 1) a b = gates w t 0 a b := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  by_cases e : i = j
  · subst j
    simp only [gates,blockDiagonal_apply_eq]
    rcases a with a|a <;> rcases b with b|b <;> try rfl
    by_cases h : a = b
    · subst b
      obtain ⟨u,v⟩ := v
      unfold Six at a
      fin_cases a <;> fin_cases u <;>
        simp_all [gate,update,Pi.single_apply,localRows]
    · simp [gate,update,diagonal_apply_ne _ h]
  · simp [gates,blockDiagonal_apply_ne _ _ _ e]

theorem wireRows (φ : Formula m c) (v : Port c) (a b : V c)
    (ha : Sum.inl a ≠ outerRow φ v) :
    wires φ (Pi.single v (1 : K)) a b = wires φ 0 a b := by
  obtain ⟨u,v⟩ := v
  by_cases e : a = b
  · subst b
    fin_cases u
    · simp [outerRow] at ha
      simp [wires,Pi.single_apply,ha]
    · simp [wires]
    · simp [outerRow] at ha
      have h : step φ a ≠ v := fun hv => ha ((step φ).eq_symm_apply.mpr hv)
      simp [wires,Pi.single_apply,h]
  · simp [wires,diagonal_apply_ne _ e]

set_option maxHeartbeats 800000 in
theorem testRows (φ : Formula m c) (v : Port c) (a b : Fin 4 × Fin c)
    (ha : Sum.inr a ≠ outerRow φ v) :
    tests (Pi.single v (1 : K)) a b = tests 0 a b := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  by_cases e : i = j
  · subst j
    simp only [tests,blockDiagonal_apply_eq]
    by_cases h : a = b
    · subst b
      obtain ⟨u,r,s⟩ := v
      fin_cases a <;> fin_cases u <;> fin_cases r <;>
        simp_all [clause,Pi.single_apply,outerRow]
    · fin_cases a <;> fin_cases b <;> simp_all [clause]
  · simp [tests,blockDiagonal_apply_ne _ _ _ e]

variable [DecidableEq F] [Fintype F]

theorem badCard {w : F} (hw : w ≠ 0) (hw' : w ≠ 1) :
    Fintype.card (Bad w) + 3 = Fintype.card F := by
  have h : Fintype.card {a : F // a = 0 ∨ a = 1 ∨ a = w} = 3 := by
    rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun a : F => a = 0 ∨ a = 1 ∨ a = w) = {0,1,w} := by
      ext
      simp
    simp [e,hw,hw',Ne.symm]
  have hl : 3 ≤ Fintype.card F := h ▸ Fintype.card_subtype_le _
  unfold Bad
  rw [Fintype.card_subtype_compl,h,Nat.sub_add_cancel hl]

def supportRows (φ : Formula m c) (w : F) (v : Port c) : Finset (Rows w c) :=
  (Finset.univ ×ˢ {v}).disjSum ((localRows v).disjSum {outerRow φ v})

theorem directionRank (φ : Formula m c) (ι : F →+* K) {w : F}
    (hw : w ≠ 0) (hw' : w ≠ 1) (t : K) (v : Port c) :
    (direction φ ι w t v).rank ≤ Fintype.card F := by
  refine le_trans (rank_le_card_of_support_subset _ (supportRows φ w v) ?_) ?_
  · rw [Function.support_subset_iff']
    intro a ha
    funext b
    change direction φ ι w t v a b = 0
    rcases a with a|a|a|a <;> rcases b with b|b|b|b <;>
      simp only [direction,Matrix.sub_apply,pencil,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,sub_self]
    · obtain ⟨r,i⟩ := a
      simp [supportRows] at ha
      by_cases e : (r,i) = b
      · subst b
        simp [bans,Pi.single_apply,Ne.symm ha]
      · simp [bans,diagonal_apply_ne _ e]
    · simp [supportRows] at ha
      exact sub_eq_zero.mpr (gateRows _ _ v a b ha)
    · simp [supportRows] at ha
      exact sub_eq_zero.mpr (wireRows φ v a b ha)
    · simp [supportRows] at ha
      exact sub_eq_zero.mpr (testRows φ v a b ha)
  · have h : (localRows v).card ≤ 2 := by
      obtain ⟨d,j⟩ := v
      fin_cases d <;> simp [localRows]
    simp only [supportRows,Finset.card_disjSum,Finset.card_product,Finset.card_univ,
      Finset.card_singleton,mul_one]
    have e := badCard hw hw'
    omega

theorem reduction (φ : Formula m c) (ι : F →+* K) (σ : K →+* K)
    (hf : ∀ a : F, σ (ι a) = ι a) {w : F} (hw : w ≠ 0) (hw' : w ≠ 1)
    {t : K} (ht : σ t = 1-t) :
    let A := pencil φ ι w t 0
    let B := direction φ ι w t
    Star σ A ∧ (∀ v, Star σ (B v) ∧ (B v).rank ≤ Fintype.card F) ∧
      ((∃ x : Port c → F, (A + ∑ v, ι (x v) • B v).det ≠ 0) ↔ Satisfiable φ) := by
  refine ⟨pencilStar φ ι w t σ hf ht _ (by simp),fun v =>
    ⟨directionStar φ ι w t σ hf ht v,directionRank φ ι hw hw' t v⟩,?_⟩
  change (∃ x : Port c → F, (pencil φ ι w t 0 +
    ∑ v, (ι ∘ x) v • direction φ ι w t v).det ≠ 0) ↔ _
  simp only [pencilExpand,pencilGood φ ι hw hw' t]

end Char2Symplectic.Critical
