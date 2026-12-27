import Mathlib
import EffectivePCFAndArborealGalois.PortraitCharacters
import EffectivePCFAndArborealGalois.PreimageAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.SquareClassCriterion

export EffectivePCFAndArborealGalois.PreimageAction (Ω Γ quad root root_square scalar scalar_inj scalar_mul root_transport child portrait action)
export EffectivePCFAndArborealGalois.PortraitCharacters (parity single_flip detects_proper)
export EffectivePCFAndArborealGalois.BinaryPortraits (W order wreath)

def adjusted (m k a : ℚ) : ℕ → ℚ
  | 0 => a-k
  | j+1 => (quad m k)^[j+1] k - a

def Independent (b : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ s : Finset ℕ, s ⊆ Finset.range n → s.Nonempty → ¬IsSquare (∏ j ∈ s, b j)

noncomputable def delta (m k : ℚ) : ℕ → Ω → Ω
  | 0, x => root k x
  | j+1, x => delta m k j (child m k x 1) * delta m k j (child m k x (-1))

theorem pair_norm (m k : ℚ) (x y : Ω) :
    (y - child m k x 1) * (y - child m k x (-1)) = quad (m : Ω) k y - x := by
  simp [child, scalar, quad]
  linear_combination -root_square k x

theorem delta_square (m k : ℚ) (x : Ω) (j : ℕ) :
    delta m k (j+1) x ^ 2 = (((quad m k)^[j+1] k : ℚ) : Ω) - x := by
  induction j generalizing x with
  | zero =>
    rw [delta, mul_pow, delta, delta, root_square, root_square, Function.iterate_one]
    have h := pair_norm m k x k
    unfold quad at *
    push_cast
    linear_combination h
  | succ j ih =>
    rw [delta, mul_pow, ih, ih, pair_norm, Function.iterate_succ_apply' (quad m k) (j+1)]
    simp [quad]

theorem radicand (m k a : ℚ) (j : ℕ) :
    delta m k j a ^ 2 = (adjusted m k a j : Ω) := by
  cases j with
  | zero => simp [delta, adjusted, root_square]
  | succ j => rw [delta_square, adjusted, Rat.cast_sub]

theorem delta_transport (m k : ℚ) (n j : ℕ) (hj : j < n) (x : Ω) (g : Γ) :
    g (delta m k j x) = scalar (parity n j (portrait m k n g x)) * delta m k j (g x) := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact root_transport k g x
    | succ j =>
      rw [delta, map_mul, ih j (by omega), ih j (by omega), parity, portrait,
        MulEquiv.apply_symm_apply, scalar_mul, delta, PreimageAction.child_transport,
        PreimageAction.child_transport]
      rcases Int.units_eq_one_or (PreimageAction.changeSign k g x) with h | h <;>
        simp only [h, one_mul, mul_one, neg_mul_neg] <;> ring

theorem descent {z : Ω} {a : ℚ} (h : z^2 = (a : Ω)) :
    IsSquare a ↔ ∀ g : Γ, g z = z := by
  constructor
  · rintro ⟨u, rfl⟩ g
    rw [Rat.cast_mul, ← sq] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl <;> simp
  · intro hf
    have hm := (InfiniteGalois.mem_bot_iff_fixed (k := ℚ) z).mpr hf
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hm
    refine ⟨r, Rat.cast_injective (α := Ω) ?_⟩
    rw [← h, Rat.cast_mul, sq]
    change z * z = algebraMap ℚ Ω r * algebraMap ℚ Ω r
    rw [hr]

theorem restriction (m k a : ℚ) (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n)
    (hn : ∀ j < n, adjusted m k a j ≠ 0) :
    IsSquare (∏ j ∈ s, adjusted m k a j) ↔
    ∀ g : Γ, ∏ j ∈ s, parity n j (action m k a n g) = 1 := by
  let z := ∏ j ∈ s, delta m k j a
  have hsq : z^2 = ((∏ j ∈ s, adjusted m k a j : ℚ) : Ω) := by
    unfold z
    rw [← Finset.prod_pow, Rat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => radicand _ _ _ i
  have hz : z ≠ 0 := by
    intro h
    have hq := Finset.prod_ne_zero_iff.mpr
      (show ∀ j ∈ s, adjusted m k a j ≠ 0 from fun j hj => hn j (Finset.mem_range.mp (hs hj)))
    rw [h, zero_pow (by decide)] at hsq
    exact hq (by exact_mod_cast hsq.symm)
  rw [descent hsq]
  apply forall_congr'
  intro g
  have eq : g z = scalar (∏ j ∈ s, parity n j (action m k a n g)) * z := by
    unfold z
    rw [map_prod]
    have h (j : ℕ) (hj : j ∈ s) : g (delta m k j a) =
        scalar (parity n j (action m k a n g)) * delta m k j a := by
      rw [delta_transport m k n j (Finset.mem_range.mp (hs hj)), map_ratCast]
      rfl
    rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib]
    simp [scalar]
  rw [eq]
  constructor
  · intro he
    apply scalar_inj
    apply mul_right_cancel₀ hz
    rw [he]
    simp [scalar]
  · intro he
    simp [he, scalar]

theorem independent_nonzero {b : ℕ → ℚ} {n : ℕ} (h : Independent b n) :
    ∀ j < n, b j ≠ 0 := by
  intro j hj he
  apply h {j} (by simpa using hj) (Finset.singleton_nonempty _)
  simp [he]

theorem surjective_iff (m k a : ℚ) (n : ℕ) (hn : ∀ j < n, adjusted m k a j ≠ 0) :
    Function.Surjective (action m k a n) ↔ Independent (adjusted m k a) n := by
  constructor
  · intro sur s hs hne sqr
    obtain ⟨j,hj⟩ := hne
    obtain ⟨w, hw⟩ := single_flip n j (Finset.mem_range.mp (hs hj))
    obtain ⟨g, hg⟩ := sur w
    have h := (restriction m k a n s hs hn).mp sqr g
    simp [hg, hw, Finset.prod_ite_eq', hj] at h
  · intro h
    by_contra he
    obtain ⟨s,hs,hne,hg⟩ := detects_proper n _ he
    exact h s hs hne ((restriction m k a n s hs hn).mpr hg)

theorem maximal_order (m k a : ℚ) (n : ℕ) (hn : ∀ j < n, adjusted m k a j ≠ 0) :
    Nat.card (action m k a n).range = 2^(2^n-1) ↔ Independent (adjusted m k a) n := by
  rw [← order n, ← surjective_iff m k a n hn, ← MonoidHom.range_eq_top]
  exact ⟨Subgroup.eq_top_of_card_eq _, fun h => by rw [h]; simp⟩

def Full (m k a : ℚ) : Prop := ∀ n, (∀ j < n, adjusted m k a j ≠ 0) ∧
    Function.Surjective (action m k a n)

theorem full_of_products {m k a : ℚ}
    (h : ∀ s : Finset ℕ, s.Nonempty → ¬IsSquare (∏ j ∈ s, adjusted m k a j)) :
    Full m k a := by
  intro n
  have hi : Independent (adjusted m k a) n := fun s _ => h s
  have hn := independent_nonzero hi
  exact ⟨hn, (surjective_iff _ _ _ _ hn).mpr hi⟩

end EffectivePCFAndArborealGalois.SquareClassCriterion

#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.pair_norm
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.delta_square
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.radicand
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.delta_transport
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.descent
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.restriction
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.independent_nonzero
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.surjective_iff
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.maximal_order
#print axioms EffectivePCFAndArborealGalois.SquareClassCriterion.full_of_products
