import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {L X K : Type*} [CommRing K]

theorem pencilRigid (meet : L → L → X)
    (sym : ∀ i j, meet i j = meet j i)
    (third : ∀ i j, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k ∧ meet i k = meet j k)
    (cover : ∀ x, ∃ i j, i ≠ j ∧ meet i j = x)
    (r c : L → K) (w : X → K)
    (off : ∀ i j, i ≠ j → r i + c j = w (meet i j)) (x y : X) :
    w x = w y := by
  have rows (i j : L) : r i = r j := by
    by_cases h : i = j
    · rw [h]
    obtain ⟨k,hi,hj,e⟩ := third i j h
    exact add_right_cancel ((off i k hi).trans ((congrArg w e).trans (off j k hj).symm))
  have cols (i j : L) : c i = c j := by
    by_cases h : i = j
    · rw [h]
    obtain ⟨k,hi,hj,e⟩ := third i j h
    have d : meet k i = meet k j := by rw [sym k i, sym k j, e]
    exact add_left_cancel ((off k i (Ne.symm hi)).trans
      ((congrArg w d).trans (off k j (Ne.symm hj)).symm))
  obtain ⟨i,j,h,f⟩ := cover x
  obtain ⟨k,l,t,g⟩ := cover y
  rw [← f, ← g, ← off i j h, ← off k l t, rows i k, cols j l]

theorem weightedJetWall [Nontrivial K] (p : ℕ) [CharP K p] (meet : L → L → X)
    (sym : ∀ i j, meet i j = meet j i)
    (third : ∀ i j, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k ∧ meet i k = meet j k)
    (cover : ∀ x, ∃ i j, i ≠ j ∧ meet i j = x)
    (r c : L → K) (w : X → K)
    (off : ∀ i j, i ≠ j → r i + c j = w (meet i j))
    (special : Fin p → X) (i j : L) (hij : i ≠ j) (a b : K)
    (left : a + c j = w (meet i j)) (right : r i + b = w (meet i j)) :
    a + b ≠ w (meet i j) + 1 + ∑ k, w (special k) := by
  have s : (∑ k, w (special k)) = 0 := by
    have e := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun k _ => pencilRigid meet sym third cover r c w off (special k) (meet i j))
    rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  have ha := add_right_cancel (left.trans (off i j hij).symm)
  have hb := add_left_cancel (right.trans (off i j hij).symm)
  rw [ha, hb, off i j hij, s, add_zero]
  exact fun e => zero_ne_one (add_left_cancel ((add_zero _).trans e))

theorem rankOneMinor (a b c d : K) : (a*c)*(b*d) - (a*d)*(b*c) = 0 := by ring

theorem unweightedWall [Nontrivial K] (p : K) (hp : p ≠ 0) (a b c d : K)
    (u : a*c = 1) (v : a*d = 1) (w : b*c = 1) : b*d ≠ 1+p := by
  intro t
  have h := rankOneMinor a b c d
  rw [u, v, w, t, one_mul, one_mul, add_sub_cancel_left] at h
  exact hp h

end KaplanskyCharZeroAndTorsionFreeGroupRings
