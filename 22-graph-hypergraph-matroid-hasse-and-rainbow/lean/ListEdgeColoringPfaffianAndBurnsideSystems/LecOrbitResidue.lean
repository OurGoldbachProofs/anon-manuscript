import ListEdgeColoringPfaffianAndBurnsideSystems.LecBurnside
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Burnside
variable {G X : Type} [Group G] [Fintype G] [Fintype X]

theorem cyclic {p : ℕ} (card : Fintype.card G = p)
    [MulAction G X] (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x)
    (P : X → Prop) [DecidablePred P]
    (fixed : ∀ (g : G), g ≠ 1 → ∀ x, g • x = x ↔ P x) :
    (∑ x, (w x : ZMod p)) = ∑ x : {x // P x}, (w x.val : ZMod p) := by
  classical
  let t := ∑ x : {x // P x}, w x.val
  let u := ∑ x, w x
  have h : (p : ℤ) ∣ (p : ℤ) * t + (u - t) := by
    have h0 := trace_dvd w hw
    rw [card, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : G))] at h0
    have eq : (∑ g ∈ Finset.univ.erase (1 : G), trace w g) =
        ∑ _ ∈ Finset.univ.erase (1 : G), t := by
      apply Finset.sum_congr rfl
      intro g hg
      have hg' := fixed g (Finset.mem_erase.mp hg).1
      unfold trace
      simp_rw [hg']
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    have ht : trace w (1 : G) = u := by simp [trace, u]
    have hp : 1 ≤ p := card ▸ Fintype.card_pos
    rw [eq, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card, Nat.cast_sub hp, Nat.cast_one, ht] at h0
    convert h0 using 1
    ring
  have h1 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr
    ((dvd_add_right (dvd_mul_right (p : ℤ) t)).mp h)
  rw [Int.cast_sub, sub_eq_zero] at h1
  simpa only [u, t, Int.cast_sum] using h1

end Burnside

end Lec
