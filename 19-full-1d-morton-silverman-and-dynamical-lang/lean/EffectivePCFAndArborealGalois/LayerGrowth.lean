import Mathlib
import EffectivePCFAndArborealGalois.PreimageAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.LayerGrowth

export EffectivePCFAndArborealGalois.PreimageAction (Ω Γ action label portrait child root root_square parent all_preimages actual_action regular quad)
export EffectivePCFAndArborealGalois.BinaryPortraits (W Leaf move faithful order card_fork wreath)

theorem leaf_card (n : ℕ) : Nat.card (Leaf n) = 2^n := by
  induction n with
  | zero => change Nat.card PUnit = _; simp
  | succ n ih =>
    change Nat.card (ℤˣ × Leaf n) = _
    rw [Nat.card_prod, ih, pow_succ', Nat.card_eq_fintype_card (α := ℤˣ),
      Fintype.card_units_int]

instance (n : ℕ) : Finite (Leaf n) := Nat.finite_of_card_ne_zero (by rw [leaf_card]; positivity)

noncomputable def last (m k a : ℚ) (n : ℕ) (v : Leaf n) (i : ℤˣ) :=
  child m k (label m k n a v) i

theorem leaf_value (m k a : ℚ) (n : ℕ) (g : Γ) (v : Leaf n) :
    g (label m k n a v) = label m k n a (move n (action m k a n g) v) := by
  rw [actual_action, map_ratCast]
  rfl

def Switches (m k a : ℚ) (n : ℕ) (s : Finset (Leaf n)) (g : Γ) : Prop := by
  classical
  exact ∀ (v : Leaf n) (i : ℤˣ), g (last m k a n v i) =
    last m k a n v (if v ∈ s then -i else i)

variable {m k a : ℚ} {n : ℕ}

theorem combine (single : ∀ v : Leaf n, ∃ g, Switches m k a n {v} g)
    (s : Finset (Leaf n)) : ∃ g, Switches m k a n s g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun v i => by simp⟩
  | @insert v s hv ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨g, hg⟩ := single v
    refine ⟨g*h, fun w i => ?_⟩
    rw [AlgEquiv.mul_apply, hh, hg]
    by_cases e : w = v
    · subst w; simp [hv]
    · simp [e]

theorem acts_same {g h : Γ} (e : action m k a (n+1) g = action m k a (n+1) h)
    (v : Leaf n) (i : ℤˣ) : g (last m k a n v i) = h (last m k a n v i) := by
  have hr : (quad (m:Ω) k)^[n+1] (last m k a n v i) = a := by
    rw [Function.iterate_succ_apply, last, parent]
    exact (all_preimages _ _ _ _ _).mpr ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := (all_preimages _ _ _ _ _).mp hr
  rw [← hu, leaf_value, leaf_value, e]

theorem separate (reg : ∀ j < n+1, (quad (m:Ω) k)^[j] k ≠ (a:Ω))
    (v : Leaf n) : last m k a n v (-1) ≠ last m k a n v 1 := by
  intro h
  have hn : label m k n a v ≠ k := by
    intro he
    apply reg n (by omega)
    have e := (all_preimages m k n (a:Ω) (label m k n a v)).mpr ⟨v,rfl⟩
    rwa [he] at e
  simp [last, child, PreimageAction.scalar] at h
  have hz := root_square k (label m k n a v)
  have hr : root k (label m k n a v) = 0 := by
    linear_combination -h / 2
  rw [hr, zero_pow (by decide)] at hz
  exact hn (sub_eq_zero.mp hz.symm)

theorem growth (reg : ∀ j < n+1, (quad (m:Ω) k)^[j] k ≠ (a:Ω))
    (single : ∀ v : Leaf n, ∃ g, Switches m k a n {v} g) :
    Nat.card (action m k a n).range * 2^(2^n) ≤ Nat.card (action m k a (n+1)).range := by
  classical
  let H := action m k a n
  let L := action m k a (n+1)
  have hl (w : H.range) : ∃ g, H g = w.val := w.property
  choose lift lift_eq using hl
  choose flip flip_eq using combine single
  let f : H.range × Finset (Leaf n) → L.range := fun p =>
    ⟨L (lift p.1 * flip p.2), lift p.1 * flip p.2, rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    have ee : L (lift x * flip s) = L (lift y * flip t) := congrArg Subtype.val he
    have hf (v : Leaf n) :
        lift x (last m k a n v (if v ∈ s then -1 else 1)) =
        lift y (last m k a n v (if v ∈ t then -1 else 1)) := by
      have z := acts_same ee v 1
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, flip_eq, flip_eq] at z
      exact z
    have hxy : x = y := by
      apply Subtype.ext
      rw [← lift_eq, ← lift_eq]
      apply faithful
      intro v
      apply regular m k n (a:Ω) (fun j hj => reg j (by omega))
      rw [← leaf_value, ← leaf_value]
      have par (g : Γ) (i : ℤˣ) :
          quad (m:Ω) k (g (last m k a n v i)) = g (label m k n a v) := by
        conv_rhs => rw [← parent m k (label m k n a v) i]
        simp [quad, last]
      exact (par _ _).symm.trans ((congrArg (quad (m:Ω) k) (hf v)).trans (par _ _))
    subst y
    have hst : s = t := by
      ext v
      have hw := (lift x).injective (hf v)
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs,ht] at hw ⊢
      · exact separate reg v hw
      · exact separate reg v hw.symm
    rw [hst]
  have hc := Nat.card_le_card_of_injective f inj
  let : Fintype (Leaf n) := Fintype.ofFinite _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Finset _), Fintype.card_finset,
      ← Nat.card_eq_fintype_card, leaf_card] at hc
  exact hc

theorem index_step (reg : ∀ j < n+1, (quad (m:Ω) k)^[j] k ≠ (a:Ω))
    (single : ∀ v : Leaf n, ∃ g, Switches m k a n {v} g) :
    (action m k a (n+1)).range.index ≤ (action m k a n).range.index := by
  have h := growth reg single
  have e : Nat.card (W (n+1)) = Nat.card (W n) * 2^(2^n) := by
    rw [order, order, ← pow_add, pow_succ (2:ℕ) n]
    congr 1
    have : 0 < (2:ℕ)^n := by positivity
    omega
  apply le_of_mul_le_mul_right _ (Nat.mul_pos
    (show 0 < Nat.card (action m k a n).range from Nat.card_pos) (by positivity : 0 < (2:ℕ)^(2^n)))
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [Subgroup.index_mul_card, ← mul_assoc, Subgroup.index_mul_card, e]

theorem tail_index {N : ℕ}
    (reg : ∀ j : ℕ, (quad (m:Ω) k)^[j] k ≠ (a:Ω))
    (sw : ∀ i ≥ N, ∀ v : Leaf i, ∃ g, Switches m k a i {v} g) (l : ℕ) (hl : N ≤ l) :
    (action m k a l).range.index ≤ 2^(2^N-1) := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [← order N, ← (action m k a N).range.index_mul_card]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  | succ l hl ih => exact (index_step (fun i _ => reg i) (sw l hl)).trans ih

end EffectivePCFAndArborealGalois.LayerGrowth

#print axioms EffectivePCFAndArborealGalois.LayerGrowth.leaf_card
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.leaf_value
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.combine
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.acts_same
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.separate
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.growth
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.index_step
#print axioms EffectivePCFAndArborealGalois.LayerGrowth.tail_index
