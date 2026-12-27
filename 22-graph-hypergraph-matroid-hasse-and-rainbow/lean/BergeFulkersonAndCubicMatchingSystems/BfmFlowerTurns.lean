import BergeFulkersonAndCubicMatchingSystems.BfmFlowerRails

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! The three missing positions of the spoke triple and the incoming
and outgoing rail triples form a permutation. A movement is positive
when the missing rail advances by one in the cyclic order. -/

def Triple (x y z : Fin 3) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem separate {h p q : Star Dir} (hh : Legal h) (hp : misses p = 1)
    (hq : misses q = 1) (hs : ∀ a, Legal (side (cell h a) (cell p a) (cell q a))) :
    Triple (owner h) (owner p) (owner q) := by
  have hz := ownerZero h hh.1
  have pz := ownerZero p hp
  have qz := ownerZero q hq
  have ah := sideMiss (hs (owner h))
  have ap := sideMiss (hs (owner p))
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · rw [hz, he, pz] at ah
    change 2 + _ = 1 at ah
    omega
  · rw [hz, he, qz] at ah
    change 1 + _ + 1 = 1 at ah
    omega
  · rw [pz, he, qz] at ap
    change _ + 1 + 1 = 1 at ap
    omega

theorem uniqueGivenPrev {h q q' : Dir} (a : Legal (side h .z q))
    (b : Legal (side h .z q')) : q = q' := by
  revert a b
  unfold Legal One
  cases h <;> cases q <;> cases q' <;> decide

theorem uniqueGivenNext {h p p' : Dir} (a : Legal (side h p .z))
    (b : Legal (side h p' .z)) : p = p' := by
  revert a b
  unfold Legal One
  cases h <;> cases p <;> cases p' <;> decide

theorem localExclusion {h p q h' p' q' : Dir}
    (a : Legal (side h p q)) (b : Legal (side h' p' q'))
    (hn : side h p q ≠ side h' p' q') (he : h = h') :
    (p = .z → p' ≠ .z) ∧ (q = .z → q' ≠ .z) := by
  subst h'
  constructor
  · rintro rfl rfl
    exact hn (by rw [uniqueGivenPrev a b])
  · rintro rfl rfl
    exact hn (by rw [uniqueGivenNext a b])

def positive (p q : Fin 3) : Bool := decide ((p.val + 1) % 3 = q.val)

def rotate (s : Bool) (p : Fin 3) : Fin 3 :=
  ⟨(p.val + if s then 1 else 2) % 3, by omega⟩

theorem rotatePositive : ∀ p q, p ≠ q → rotate (positive p q) p = q := by decide +kernel

/-- If two spoke permutations agree at a nonzero entry, the two rows
must agree on the sense of rotation. The implication is a six-index
fact about permutations on three letters. -/
theorem sameSense : ∀ h h' t p q p' q' : Fin 3,
    h ≠ h' → h ≠ t → h' ≠ t →
    Triple h p q → Triple h' p' q' →
    (p = t → p' ≠ t) → (q = t → q' ≠ t) → positive p q = positive p' q' := by
  unfold Triple
  decide +kernel

theorem senseFromLeaf {h p q h' p' q' : Star Dir} {t : Fin 3}
    (he : cell h t = cell h' t) (hd : Triple (owner h) (owner h') t)
    (h₀ : Triple (owner h) (owner p) (owner q))
    (h₁ : Triple (owner h') (owner p') (owner q'))
    (hp : misses p = 1) (hq : misses q = 1)
    (hp' : misses p' = 1) (hq' : misses q' = 1)
    (a : Legal (side (cell h t) (cell p t) (cell q t)))
    (b : Legal (side (cell h' t) (cell p' t) (cell q' t)))
    (hn : side (cell h t) (cell p t) (cell q t) ≠
      side (cell h' t) (cell p' t) (cell q' t)) :
    positive (owner p) (owner q) = positive (owner p') (owner q') := by
  have hl := localExclusion a b hn he
  refine sameSense _ _ _ _ _ _ _ hd.1 hd.2.1 hd.2.2 h₀ h₁ ?_ ?_
  · intro hx hy
    exact hl.1 (hx ▸ ownerZero p hp : cell p t = .z)
      (hy ▸ ownerZero p' hp' : cell p' t = .z)
  · intro hx hy
    exact hl.2 (hx ▸ ownerZero q hq : cell q t = .z)
      (hy ▸ ownerZero q' hq' : cell q' t = .z)

end Bfm.Flower
