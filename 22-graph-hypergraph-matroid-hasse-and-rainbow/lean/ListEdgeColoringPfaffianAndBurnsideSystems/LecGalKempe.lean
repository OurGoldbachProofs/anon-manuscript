import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E} {c : E → ℕ}

/-- From the left root follow a colour-b edge out and a colour-a edge back.
The inductive definition needs no choice of a particular alternating path. -/
inductive LeftReach (L : E → A) (R : E → B) (s : Finset E)
    (c : E → ℕ) (a b : ℕ) (root : A) : A → Prop where
  | start : LeftReach L R s c a b root root
  | extend {x y : E} (hx : x ∈ s) (hy : y ∈ s)
      (hc : c x = b) (hd : c y = a) (hr : R x = R y)
      (prev : LeftReach L R s c a b root (L x)) :
      LeftReach L R s c a b root (L y)

def RightReach (L : E → A) (R : E → B) (s : Finset E)
    (c : E → ℕ) (a b : ℕ) (root : A) (v : B) : Prop :=
  ∃ x ∈ s, c x = b ∧ R x = v ∧ LeftReach L R s c a b root (L x)

variable {a b : ℕ} {root : A} {sink : B} {e : E}

theorem right_unreached (hm : ∀ x ∈ s, R x = sink → c x ≠ b) :
    ¬ RightReach L R s c a b root sink := by
  rintro ⟨x, hx, hxb, hxr, _⟩
  exact hm x hx hxr hxb

theorem reach_b (hp : ProperOn L R s c) (he : e ∈ s) (heb : c e = b) :
    LeftReach L R s c a b root (L e) ↔ RightReach L R s c a b root (R e) := by
  refine ⟨fun h => ⟨e, he, heb, rfl, h⟩, ?_⟩
  rintro ⟨x, hx, hxb, hr, hxL⟩
  have eq := hp.eq_of_color hx he (.inr hr) (hxb.trans heb.symm)
  exact eq ▸ hxL

theorem left_predecessor {u : A} (h : LeftReach L R s c a b root u) :
    u = root ∨ ∃ y ∈ s, c y = a ∧ L y = u ∧ RightReach L R s c a b root (R y) := by
  cases h with
  | start => exact .inl rfl
  | @extend x y hx hy hc hd hr prev =>
    exact .inr ⟨y, hy, hd, rfl, x, hx, hc, hr, prev⟩

theorem reach_a (hp : ProperOn L R s c) (hm : ∀ x ∈ s, L x = root → c x ≠ a)
    (he : e ∈ s) (hea : c e = a) :
    LeftReach L R s c a b root (L e) ↔ RightReach L R s c a b root (R e) := by
  constructor
  · intro h
    rcases left_predecessor h with hr | ⟨y, hy, hya, hl, hyR⟩
    · exact (hm e he hr hea).elim
    have eq := hp.eq_of_color hy he (.inl hl) (hya.trans hea.symm)
    exact eq ▸ hyR
  rintro ⟨x, hx, hxb, hr, hxL⟩
  exact .extend hx he hxb hea hr hxL

/-- The same swap can be read at either endpoint of every coloured edge. -/
theorem coherent_swap (hp : ProperOn L R s c) (hm : ∀ x ∈ s, L x = root → c x ≠ a)
    (he : e ∈ s) :
    (by
      classical
      exact (if LeftReach L R s c a b root (L e) then Equiv.swap a b (c e) else c e) =
        (if RightReach L R s c a b root (R e) then Equiv.swap a b (c e) else c e)) := by
  classical
  by_cases ha : c e = a
  · simp only [reach_a hp hm he ha]
  by_cases hb : c e = b
  · simp only [reach_b hp he hb]
  simp only [Equiv.swap_apply_of_ne_of_ne ha hb, ite_self]

theorem kempe_swap (hp : ProperOn L R s c) {k : ℕ} (hk : ∀ x ∈ s, c x < k)
    (ha : a < k) (hb : b < k)
    (hl : ∀ x ∈ s, L x = root → c x ≠ a) (hr : ∀ x ∈ s, R x = sink → c x ≠ b) :
    ∃ d : E → ℕ, ProperOn L R s d ∧ (∀ x ∈ s, d x < k) ∧
      (∀ x ∈ s, L x = root → d x ≠ b) ∧ (∀ x ∈ s, R x = sink → d x ≠ b) := by
  classical
  let d := fun x => if LeftReach L R s c a b root (L x) then Equiv.swap a b (c x) else c x
  have atRight (x : E) (hx : x ∈ s) :
      d x = (if RightReach L R s c a b root (R x) then Equiv.swap a b (c x) else c x) :=
    coherent_swap (b := b) hp hl hx
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have hne := hp x hx y hy h
    rcases h.2 with hxy | hxy
    · dsimp [d]
      rw [hxy]
      split
      · exact (Equiv.swap a b).injective.ne hne
      exact hne
    rw [atRight x hx, atRight y hy, hxy]
    split
    · exact (Equiv.swap a b).injective.ne hne
    exact hne
  · intro x hx
    dsimp [d]
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | exact ha | exact hb | exact hk x hx
  · intro x hx hxL
    dsimp [d]
    rw [hxL, ite_eq_left LeftReach.start]
    exact fun hh => hl x hx hxL ((Equiv.swap a b).injective
      (hh.trans (Equiv.swap_apply_left a b).symm))
  intro x hx hxR
  rw [atRight x hx, hxR, ite_eq_right (right_unreached hr)]
  exact hr x hx hxR

end Lec.Galvin
