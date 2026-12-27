module
public import ExpandersDiscrepancyAndTucker.OctParity

/-! Signed sets model the faces of an octahedron. A cochain is split by choosing one
of each opposite pair of nonempty faces. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

abbrev Face (α : Type) := Finset (α × Bool)

def twin (x : α × Bool) : α × Bool := (x.1, !x.2)

omit [DecidableEq α] in
@[simp] theorem twin_twin (x : α × Bool) : twin (twin x) = x := by
  simp [twin]

def swapSign (α : Type) : (α × Bool) ↪ (α × Bool) :=
  ⟨twin, (show Function.Involutive (@twin α) from twin_twin).injective⟩

def opp (s : Face α) := s.map (swapSign α)

def Signed (s : Face α) : Prop := ∀ x ∈ s, twin x ∉ s

variable {s t : Face α}

omit [DecidableEq α] in
@[simp] theorem mem_opp (x : α × Bool) : x ∈ opp s ↔ twin x ∈ s := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_map.mp h
    simpa [swapSign] using hy
  · exact fun h => mem_map.mpr ⟨twin x, h, twin_twin x⟩

omit [DecidableEq α] in
@[simp] theorem opp_opp (s : Face α) : opp (opp s) = s := by
  ext
  simp

omit [DecidableEq α] in
@[simp] theorem opp_empty : opp (∅ : Face α) = ∅ := by
  exact map_empty _

omit [DecidableEq α] in
theorem opp_ne (hs : Signed s) (hn : s.Nonempty) : opp s ≠ s := by
  obtain ⟨x, hx⟩ := hn
  intro he
  exact hs x hx ((mem_opp x).mp (he.symm ▸ hx))

omit [DecidableEq α] in
theorem Signed.opp_signed (hs : Signed s) : Signed (opp s) :=
  fun x hx hy => hs (twin x) ((mem_opp x).mp hx) ((mem_opp _).mp hy)

omit [DecidableEq α] in
theorem Signed.mono (hs : Signed s) (ht : t ⊆ s) : Signed t :=
  fun x hx hy => hs x (ht hx) (ht hy)

omit [DecidableEq α] in
theorem Signed.inj (hs : Signed s) : Set.InjOn Prod.fst (s : Set (α × Bool)) := by
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy (h : a = c)
  subst c
  cases b <;> cases d
  · rfl
  · exact (hs _ hx hy).elim
  · exact (hs _ hx hy).elim
  · rfl

theorem Signed.insert (hs : Signed s) {x : α × Bool} (hx : twin x ∉ s) :
    Signed (insert x s) := by
  intro y hy hz
  rcases mem_insert.mp hy with he | h
  · subst y
    rcases mem_insert.mp hz with he | h
    · obtain ⟨a, b⟩ := x
      cases b <;> simp [twin] at he
    · exact hx h
  · rcases mem_insert.mp hz with he | h'
    · subst x
      exact hx (by simpa using h)
    · exact hs _ h h'

@[simp] theorem opp_insert (x : α × Bool) (s : Face α) :
    opp (insert x s) = insert (twin x) (opp s) :=
  map_insert _ _ _

theorem opp_erase (x : α × Bool) (s : Face α) :
    opp (s.erase x) = (opp s).erase (twin x) :=
  map_erase _ _ _

/- Cochains in each dimension chosen without reference to the labeling. -/
open scoped Classical in
noncomputable def half : ℕ → Co (α × Bool)
  | 0 => fun s => if s = ∅ then 1 else 0
  | k + 1 => fun s => if WellOrderingRel s (opp s) then delta (half k) s else 0

theorem half_support (s : Face α) (k : ℕ) (h : s.card < k) : half k s = 0 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [half]
    have eq : delta (half k) s = 0 := by
      refine sum_eq_zero fun a ha => ih _ ?_
      rw [card_erase_of_mem ha]
      have := card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
      omega
    simp [eq]

theorem delta_opp (f : Co (α × Bool)) (s : Face α) :
    delta f (opp s) = delta (fun t => f (opp t)) s := by
  unfold delta
  simp only [opp, sum_map, map_erase]


theorem half_step (k : ℕ) (hs : Signed s)
    (he : delta (half k) (opp s) = delta (half k) s) :
    half (k + 1) s + half (k + 1) (opp s) = delta (half k) s := by
  by_cases hn : s.Nonempty
  · rcases trichotomous_of WellOrderingRel s (opp s) with h | h | h
    · simp [half, h, asymm_of _ h]
    · exact (opp_ne hs hn h.symm).elim
    · simp [half, h, asymm_of _ h, he]
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp [half, delta]

/-- The coboundary in each dimension is invariant on opposite faces. -/
theorem half_split (k : ℕ) (s : Face α) (hs : Signed s) :
    half (k + 1) s + half (k + 1) (opp s) = delta (half k) s := by
  induction k generalizing s with
  | zero =>
    apply half_step _ hs
    rw [delta_opp]
    refine sum_congr rfl fun x _ => ?_
    have h : ∀ t : Face α, opp t = ∅ ↔ t = ∅ := by
      intro t
      constructor
      · intro h
        simpa using congrArg opp h
      · exact fun ht => by rw [ht, opp_empty]
    simp [half, h]
  | succ k ih =>
    apply half_step _ hs
    rw [delta_opp]
    apply add_left_cancel (a := delta (half (k + 1)) s)
    rw [CharTwo.add_self_eq_zero, ← Pi.add_apply, ← delta_add]
    refine Eq.trans ?_ (delta_sq (half k) s)
    exact sum_congr rfl fun x _ => ih (s.erase x) (hs.mono (erase_subset _ _))

end ExpandersDiscrepancyAndTucker.Oct
