module
public import InterlacingAndEntropy.EntropyBlocks

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Finset I)

theorem blocks_matching (h : blocks A) : (matchings A).Nonempty := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, mem_filter.mpr ⟨mem_univ _, fun i => (hσ i i).mpr rfl⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem identical_rows (h : blocks A) {a i j : I} (hi : a ∈ A i) (hj : a ∈ A j) :
    A i = A j := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨k, rfl⟩ := σ.surjective a
  exact ((hσ i k).mp hi).trans ((hσ j k).mp hj).symm

def flipCols (h : blocks A) {i a b : I} (ha : a ∈ A i) (hb : b ∈ A i)
    (w : matchings A) : matchings A := by
  refine ⟨swap a b * w.val, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
  rw [Perm.mul_apply]
  have hw := allowed A w j
  by_cases hx : w.val j = a
  · rw [hx, swap_apply_left, identical_rows A h (hx ▸ hw) ha]
    exact hb
  by_cases hy : w.val j = b
  · rw [hy, swap_apply_right, identical_rows A h (hy ▸ hw) hb]
    exact ha
  rw [swap_apply_of_ne_of_ne hx hy]
  exact hw

theorem flip_fiber (h : blocks A) (p : Perm I) (i : I)
    {x : earlier p i → I} {a b : I} (ha : a ∈ choices A p i x) (hb : b ∈ choices A p i x)
    {u v : I} (he : swap a b u = v) (w : matchings A)
    (hw : (history A p i w, w.val i) = (x, u)) :
    let t := flipCols A h (mem_filter.mp ha).1 (mem_filter.mp hb).1 w
    (history A p i t, t.val i) = (x, v) := by
  obtain ⟨hx, hu⟩ := Prod.mk.inj hw
  apply Prod.ext
  · apply funext
    intro j
    change swap a b (history A p i w j) = x j
    rw [hx, swap_apply_of_ne_of_ne ((mem_filter.mp ha).2 j) ((mem_filter.mp hb).2 j)]
  · change swap a b (w.val i) = v
    rw [hu, he]

theorem flip_twice (h : blocks A) {i a b : I} (ha : a ∈ A i) (hb : b ∈ A i)
    (w : matchings A) :
    flipCols A h ha hb (flipCols A h ha hb w) = w := by
  apply Subtype.ext
  change swap a b * (swap a b * w.val) = w.val
  rw [← mul_assoc, swap_mul_self, one_mul]

theorem uniform_transport {Ω α : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → α) (a b : α) (f : Ω → Ω) (hf : Function.Involutive f)
    (ha : ∀ w, X w = a → X (f w) = b) (hb : ∀ w, X w = b → X (f w) = a) :
    mass (uniform Ω) X a = mass (uniform Ω) X b := by
  apply sum_bij' (fun x _ => f x) (fun x _ => f x)
  · exact fun v hv => mem_filter.mpr ⟨mem_univ _, ha v (mem_filter.mp hv).2⟩
  · exact fun v hv => mem_filter.mpr ⟨mem_univ _, hb v (mem_filter.mp hv).2⟩
  · exact fun v _ => hf v
  · exact fun v _ => hf v
  · exact fun _ _ => rfl

theorem tight_of_blocks [Nonempty (matchings A)] (h : blocks A) :
    tight A (uniform (matchings A)) := by
  intro p i
  apply cond_uniform _ (history A p i) (fun u => u.val i) (choices A p i) (permitted A p i)
  intro w y hy
  have hw := permitted A p i w
  let f := flipCols A h (mem_filter.mp hy).1 (mem_filter.mp hw).1
  apply uniform_transport _ _ _ f (flip_twice A h _ _)
  · exact flip_fiber A h p i hy hw (swap_apply_left _ _)
  · exact flip_fiber A h p i hy hw (swap_apply_right _ _)

theorem tight_iff [Nonempty (matchings A)] :
    (#(matchings A) : ℝ) = bound A ↔ tight A (uniform (matchings A)) := by
  have hs : (matchings A).Nonempty := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (matchings A))
    exact ⟨_, w.prop⟩
  have hp : 0 < (#(matchings A) : ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [← (show log (#(matchings A) : ℝ) = log (bound A) ↔ _ from
      ⟨log_injOn_pos hp (bound_pos A), congrArg log⟩), log_bound, ← log_count]
  exact (matching_entropy A _).2

theorem equality : (#(matchings A) : ℝ) = bound A ↔ blocks A := by
  constructor
  · intro he
    have hp : 0 < (#(matchings A) : ℝ) := he.symm ▸ bound_pos A
    have hs : (matchings A).Nonempty := card_pos.mp (by exact_mod_cast hp)
    have : Nonempty (matchings A) := hs.to_subtype
    exact blocks_of_tight A _ ((tight_iff A).mp he) (Classical.choice this)
  · intro h
    have : Nonempty (matchings A) := (blocks_matching A h).to_subtype
    exact (tight_iff A).mpr (tight_of_blocks A h)

theorem bregman_iff (M : Matrix I I ℝ) (h : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.permanent = (∏ i, (Nat.factorial #(rows M i) : ℝ) ^ (1 / (#(rows M i) : ℝ))) ↔
    ∃ σ : Perm I, ∀ i j, M i (σ j) = 1 ↔ rows M i = rows M j := by
  rw [permanent_count M h]
  change _ = bound (rows M) ↔ _
  rw [equality]
  simp [blocks, rows]

end InterlacingAndEntropy.Entropy
