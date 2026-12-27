import BergeFulkersonAndCubicMatchingSystems.BfmMazExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Simplicity and absence of bridges of the expansion are independent
of the matching argument. Both hold also when two old edges are parallel. -/

variable {V E : Type}

theorem block_no_parallel : ∀ i j, blockLeft i = blockLeft j →
    blockRight i = blockRight j → i = j := by decide

theorem block_no_reverse : ∀ i j, i ≠ 14 → i ≠ 15 →
    blockLeft i = blockRight j → blockRight i = blockLeft j → False := by decide

theorem left_compatible (G : Graph V E) (e : E) (i j : Fin 16)
    (h : expLeft G (e,i) = expLeft G (e,j)) : blockLeft i = blockLeft j := by
  simp only [expLeft] at h
  split at h <;> split at h
  all_goals repeat' split at h
  all_goals simp_all [G.proper e, (G.proper e).symm]

theorem expLeft_inner_iff (G : Graph V E) (p q : BigE E) :
    expLeft G p = expRight V q ↔
      p.2 ≠ 14 ∧ p.2 ≠ 15 ∧ p.1 = q.1 ∧ blockLeft p.2 = blockRight q.2 := by
  unfold expLeft expRight
  split <;> simp_all
  split <;> simp_all

theorem expand_simple [DecidableEq V] (G : Graph V E) : Simple (expand G) := by
  rintro ⟨e,i⟩ ⟨a,j⟩ (⟨hl,hr⟩ | ⟨hl,hr⟩)
  · change expRight V (e,i) = expRight V (a,j) at hr
    simp only [expRight, Sum.inr.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, hh⟩ := hr
    rw [block_no_parallel i j (left_compatible G e i j hl) hh]
  · have h₁ := (expLeft_inner_iff G (e,i) (a,j)).mp hl
    have h₂ := (expLeft_inner_iff G (a,j) (e,i)).mp hr.symm
    exact (block_no_reverse i j h₁.1 h₁.2.1 h₁.2.2.2 h₂.2.2.2.symm).elim

/-- For a proposed singleton cut the side of every vertex of the same
block agrees, even in the block containing the proposed bridge. -/
theorem block_constant (G : Graph V E) (d : BigE E) (f : BigV V E → Bool)
    (h : ∀ k, k ≠ d → f (expLeft G k) = f (expRight V k))
    (e : E) (i j : Fin 10) : f (.inr (e,i)) = f (.inr (e,j)) := by
  have hh : ∀ k : Fin 14, k.castSucc.castSucc ≠ d.2 →
      f (.inr (e,pl k.castSucc)) = f (.inr (e,pr k.castSucc)) := by
    intro k hk
    have ht := h (e,k.castSucc.castSucc) (fun h' => hk (congrArg Prod.snd h'))
    have hl : ∀ a : Fin 14, expLeft G (e,a.castSucc.castSucc) =
        .inr (e,pl a.castSucc) := by
      intro a
      fin_cases a <;> rfl
    have hr : ∀ a : Fin 14, expRight V (e,a.castSucc.castSucc) =
        .inr (e,pr a.castSucc) := by
      intro a
      fin_cases a <;> rfl
    rw [hl, hr] at ht
    exact ht
  have hc := inner_connected (fun v => f (.inr (e,v))) d.2 hh
  exact (hc i).trans (hc j).symm

theorem old_edge_constant (G : Graph V E) (hb : Bridgeless G)
    (d : BigE E) (f : BigV V E → Bool)
    (h : ∀ k, k ≠ d → f (expLeft G k) = f (expRight V k)) :
    f (.inl (G.left d.1)) = f (.inl (G.right d.1)) := by
  apply hb d.1 (fun v => f (.inl v))
  intro e he
  have hl : f (.inl (G.left e)) = f (.inr (e,4)) :=
    h (e,14) (fun ht => he (congrArg Prod.fst ht))
  have hr : f (.inl (G.right e)) = f (.inr (e,9)) :=
    h (e,15) (fun ht => he (congrArg Prod.fst ht))
  exact (hl.trans (block_constant G d f h e 4 9)).trans hr.symm

theorem expand_bridgeless [DecidableEq V] (G : Graph V E) (hb : Bridgeless G) :
    Bridgeless (expand G) := by
  rintro ⟨e,i⟩ f h
  have hc := block_constant G (e,i) f h e
  have ho : f (.inl (G.left e)) = f (.inl (G.right e)) :=
    old_edge_constant G hb (e,i) f h
  by_cases h₁ : i = 14
  · subst i
    have hr : f (.inl (G.right e)) = f (.inr (e,9)) :=
      h (e,15) (fun h' => (by decide : (15 : Fin 16) ≠ 14) (congrArg Prod.snd h'))
    exact (ho.trans hr).trans (hc 9 4)
  by_cases h₂ : i = 15
  · subst i
    have hl : f (.inl (G.left e)) = f (.inr (e,4)) :=
      h (e,14) (fun h' => (by decide : (14 : Fin 16) ≠ 15) (congrArg Prod.snd h'))
    exact (ho.symm.trans hl).trans (hc 4 9)
  change f (expLeft G (e,i)) = f (expRight V (e,i))
  simp only [expLeft, expRight, h₁, h₂, ↓reduceIte]
  exact hc _ _

end Bfm.Maz
