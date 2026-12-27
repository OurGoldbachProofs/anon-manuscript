import BergeFulkersonAndCubicMatchingSystems.BfmMazRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Replace each original edge e by its own block. Positions 0–13
are internal. Positions 14 and 15 attach the old endpoints to vertices
4 and 9 respectively. Every new edge has its second endpoint inside
its own block. -/

variable {V E A B : Type}

def mapStar (f : A → B) (s : A × A × A) : B × B × B :=
  (f s.1, f s.2.1, f s.2.2)

theorem mapStar_distinct (f : A → B) (hf : Function.Injective f)
    {s : A × A × A} (hs : distinct s) : distinct (mapStar f s) :=
  ⟨fun h => hs.1 (hf h), fun h => hs.2.1 (hf h), fun h => hs.2.2 (hf h)⟩

theorem mapStar_occurs (f : A → B) (s : A × A × A) (b : B) :
    occurs b (mapStar f s) ↔ ∃ a, occurs a s ∧ b = f a := by
  constructor
  · rintro (h | h | h)
    · exact ⟨s.1, Or.inl rfl, h⟩
    · exact ⟨s.2.1, Or.inr (Or.inl rfl), h⟩
    · exact ⟨s.2.2, Or.inr (Or.inr rfl), h⟩
  · rintro ⟨a, (h | h | h), rfl⟩
    · exact Or.inl (congrArg f h)
    · exact Or.inr (Or.inl (congrArg f h))
    · exact Or.inr (Or.inr (congrArg f h))

def blockLeft : Fin 16 → Fin 10 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 9]

def blockRight : Fin 16 → Fin 10 :=
  ![1, 2, 3, 4, 0, 7, 8, 9, 5, 6, 5, 6, 7, 8, 4, 9]

theorem block_incidence : ∀ i j, occurs j (splitStar i) ↔
    (j ≠ 14 ∧ j ≠ 15 ∧ blockLeft j = i) ∨ blockRight j = i := by
  unfold occurs
  decide

theorem block_distinct : ∀ i, distinct (splitStar i) := by
  unfold distinct
  decide

theorem block_proper : ∀ j, j ≠ 14 → j ≠ 15 → blockLeft j ≠ blockRight j := by
  decide

abbrev BigV (V E : Type) := V ⊕ (E × Fin 10)
abbrev BigE (E : Type) := E × Fin 16

def expLeft (G : Graph V E) (p : BigE E) : BigV V E :=
  if p.2 = 14 then .inl (G.left p.1) else
    if p.2 = 15 then .inl (G.right p.1) else .inr (p.1, blockLeft p.2)

def expRight (V : Type) (p : BigE E) : BigV V E := .inr (p.1, blockRight p.2)

theorem exp_proper (G : Graph V E) (p : BigE E) :
    expLeft G p ≠ expRight V p := by
  unfold expLeft expRight
  split
  · simp
  split
  · simp
  next h₁ h₂ => simp [block_proper p.2 h₁ h₂]

theorem exp_inner (G : Graph V E) (e : E) (i : Fin 10) (p : BigE E) :
    occurs p (mapStar (fun j => (e,j)) (splitStar i)) ↔
      expLeft G p = .inr (e,i) ∨ expRight V p = .inr (e,i) := by
  rcases p with ⟨a, j⟩
  rw [mapStar_occurs]
  by_cases he : a = e
  · subst a
    simp only [Prod.mk.injEq, true_and, block_incidence]
    by_cases h₁ : j = 14
    · simp [expLeft, expRight, h₁]
    by_cases h₂ : j = 15
    · simp [expLeft, expRight, h₂]
    simp [expLeft, expRight, h₁, h₂]
  · simp only [expLeft, expRight]
    split
    · simp [he]
    split <;> simp [he]

variable [DecidableEq V]

def port (G : Graph V E) (v : V) (e : E) : BigE E :=
  (e, if G.left e = v then 14 else 15)

theorem port_injective (G : Graph V E) (v : V) : Function.Injective (port G v) :=
  fun _ _ h => congrArg Prod.fst h

def expStar (G : Graph V E) : BigV V E → BigE E × BigE E × BigE E
  | .inl v => mapStar (port G v) (G.star v)
  | .inr (e,i) => mapStar (fun j => (e,j)) (splitStar i)

theorem exp_distinct (G : Graph V E) : ∀ v, distinct (expStar G v)
  | .inl v => mapStar_distinct _ (port_injective G v) (G.distinctAt v)
  | .inr (e,i) => mapStar_distinct (fun j => (e,j)) (fun _ _ h => congrArg Prod.snd h)
      (block_distinct i)

theorem exp_outer (G : Graph V E) (v : V) (p : BigE E) :
    occurs p (expStar G (.inl v)) ↔
      expLeft G p = .inl v ∨ expRight V p = .inl v := by
  rcases p with ⟨a,j⟩
  rw [expStar, mapStar_occurs]
  simp only [port, Prod.mk.injEq, G.incident, expLeft, expRight]
  by_cases h₁ : j = 14
  · subst j
    simp only [↓reduceIte, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨k, _, rfl, hk⟩
      split at hk
      · assumption
      · contradiction
    · intro h
      exact ⟨a, Or.inl h, rfl, (ite_eq_left h).symm⟩
  by_cases h₂ : j = 15
  · subst j
    simp only [h₁, ↓reduceIte, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨k, (h | h), rfl, hk⟩
      · rw [ite_eq_left h] at hk
        contradiction
      · exact h
    · intro h
      have hn : G.left a ≠ v := fun hv => G.proper a (hv.trans h.symm)
      exact ⟨a, Or.inr h, rfl, (ite_eq_right hn).symm⟩
  simp only [h₁, h₂, ↓reduceIte, reduceCtorEq, or_self, iff_false]
  rintro ⟨k, _, _, hk⟩
  split at hk <;> contradiction

def expand (G : Graph V E) : Graph (BigV V E) (BigE E) where
  left := expLeft G
  right := expRight V
  star := expStar G
  proper := exp_proper G
  distinctAt := exp_distinct G
  incident := by
    rintro (v | ⟨e,i⟩)
    · exact exp_outer G v
    · exact exp_inner G e i

end Bfm.Maz
