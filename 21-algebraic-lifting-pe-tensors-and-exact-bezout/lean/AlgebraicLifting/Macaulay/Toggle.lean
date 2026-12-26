import AlgebraicLifting.Macaulay.Triangular

/-! Pair all higher corrections by toggling the last divisible power. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

def toggle (i : Fin n) (T : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ T then T.erase i else insert i T

theorem toggle_twice (i : Fin n) (T : Finset (Fin n)) :
    toggle i (toggle i T) = T := by
  by_cases h : i ∈ T <;> simp [toggle,h]

theorem toggle_parity (i : Fin n) (T : Finset (Fin n)) (h : T.card % 2 = b.toNat) :
    (toggle i T).card % 2 = (!b).toNat := by
  unfold toggle
  split_ifs with hi
  · have := card_erase_add_one hi
    cases b <;> simp at h ⊢ <;> omega
  rw [card_insert_of_notMem hi]
  cases b <;> simp at h ⊢ <;> omega

def leftover (p : Free d o b) : Prop :=
  marks p = if b then {lastHit o (row p)} else ∅

instance (p : Free d o b) : Decidable (leftover p) := by unfold leftover; infer_instance

abbrev Extra (d : Fin n → ℕ) (o : Order n) (b : Bool) :=
  {p : Free d o b // ¬leftover p}

theorem has_mark (p : Free d o b) (h : marks p = ∅ → b = false → False) :
    nonreduced (row p) := by
  have hs : (marks p).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have hh : (marks p).card % 2 = b.toNat := p.val.property.2
    apply h he
    cases b <;> simp_all
  obtain ⟨i,hi⟩ := hs
  exact (nonreduced_iff _).mpr ⟨_,i,fun h' => p.property (by rw [h']; exact hi),
    hit.mp (first_mem _ _),hit.mp (p.val.property.1 hi)⟩

def flipLast (p : Extra d o b) : Extra d o (!b) :=
  let i := lastHit o (row p.val)
  let T := marks p.val
  let hn : first o (row p.val) ≠ i :=
    (first_ne_last _ _).mpr (has_mark p.val (by
      intro he hb
      apply p.property
      subst b
      exact he))
  ⟨⟨⟨(row p.val,toggle i T), by
    refine ⟨?_,toggle_parity _ _ p.val.val.property.2⟩
    unfold toggle
    split
    · exact (erase_subset _ _).trans p.val.val.property.1
    exact insert_subset (last_mem _ _) p.val.val.property.1⟩, by
      change first o (row p.val) ∉ toggle i T
      have h : first o (row p.val) ∉ T := p.val.property
      unfold toggle
      split <;> simp [h,hn]⟩,by
    intro he
    apply p.property
    change toggle i T = if !b then {i} else ∅ at he
    change T = if b then {i} else ∅
    rw [← toggle_twice i T,he]
    cases b <;> simp [toggle]⟩

def extraEquiv (d : Fin n → ℕ) (o : Order n) : Extra d o false ≃ Extra d o true where
  toFun := flipLast
  invFun := flipLast
  left_inv _ :=  Subtype.ext (free_ext rfl (toggle_twice _ _))
  right_inv _ :=  Subtype.ext (free_ext rfl (toggle_twice _ _))

theorem last_mono {p q : Free d o b} {f : Fin n → Form n R} (h : marks q ≠ ∅)
    (he : tiled d o b f p q ≠ 0) :
    o (lastHit o (row q)) ≤ o (lastHit o (row p)) := by
  have hq := has_mark q (fun e _ => h e)
  have hu := (first_ne_last o _).mpr hq
  rw [tiled,of_apply,ite_eq_left (tiled_same he),matrixFor,of_apply] at he
  exact le_last o (preserves he (last_mem o _) hu.symm)

theorem last_weight (o : Order n) {f : Fin n → Form n R} {s t : Rows d}
    (h : nonreduced t) (he : matrixFor d o f s t ≠ 0) :
    o (lastHit o t) ≤ o (lastHit o s) :=
  le_last o (preserves he (last_mem o _) ((first_ne_last _ _).mpr h).symm)

end AlgebraicLifting.Macaulay
