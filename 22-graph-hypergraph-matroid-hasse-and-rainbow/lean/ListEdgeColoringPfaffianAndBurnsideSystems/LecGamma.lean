import ListEdgeColoringPfaffianAndBurnsideSystems.LecRelabel
import ListEdgeColoringPfaffianAndBurnsideSystems.LecMixedSupport
import ListEdgeColoringPfaffianAndBurnsideSystems.LecDevelop

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers
variable {p : ℕ}

theorem shift_add (a b c d : F p) :
    shift (a+c) (b+d) = (shift c d).trans (shift a b) := by
  apply Equiv.ext
  rintro (i | i) <;> simp [add_assoc]

def move (a b t : F p) (c : Board p) :=
  relabel (shift a b) (shift t 0) (by simp) c

theorem move_fixed (a b t : F p) (c : Board p) :
    move a b t c = c ↔ Stable a b t c :=
  relabel_fixed _ _ _ _

theorem stay (c : Board p) : move 0 0 0 c = c := by
  apply (move_fixed _ _ _ _).mpr
  intro i j
  rw [zero_translation, zero_translation, zero_translation]

theorem moves (a b t a' b' t' : F p) (c : Board p) :
    move (a + a') (b + b') (t + t') c = move a b t (move a' b' t' c) := by
  have eq : shift (t+t') 0 = (shift t' 0).trans (shift t 0) := by
    simpa only [add_zero] using shift_add t 0 t' 0
  unfold move
  simp only [shift_add a b a' b', eq]
  rfl

abbrev Gamma (p : ℕ) := Multiplicative (F p × F p × F p)

@[instance_reducible] def movesAction (p : ℕ) : MulAction (Gamma p) (Board p) where
  smul g := move g.toAdd.1 g.toAdd.2.1 g.toAdd.2.2
  one_smul := stay
  mul_smul _ _ := moves _ _ _ _ _ _

variable [Fact p.Prime]

noncomputable def fixedSum (a b t : F p) : ℤ := by
  classical
  exact ∑ c : Board p, if Stable a b t c then weight c else 0

theorem mass (p : ℕ) [Fact p.Prime] :
    (p : ℤ)^3 ∣ ∑ a : F p, ∑ b : F p, ∑ t : F p, fixedSum a b t := by
  classical
  let _ := movesAction p
  have hw (g : Gamma p) (c : Board p) : weight (g • c) = weight c :=
    weight_relabel (shift g.toAdd.1 g.toAdd.2.1) (shift g.toAdd.2.2 0) (by simp) c
  have h := Burnside.trace_dvd _ hw
  have eq : (Fintype.card (Gamma p) : ℤ) = (p : ℤ)^3 := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Gamma p ≃ F p × F p × F p)]
    simp [Fintype.card_prod, F, ZMod.card, pow_succ, mul_assoc]
  rw [eq, ← Equiv.sum_comp (Multiplicative.ofAdd : (F p × F p × F p) ≃ Gamma p),
    Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type, Burnside.trace, show ∀ (a b t : F p) (c : Board p),
    (Multiplicative.ofAdd (a,b,t) : Gamma p) • c = move a b t c from fun _ _ _ _ => rfl,
    move_fixed] at h
  exact h

theorem all_diagonal (c : Board p) : Stable 1 1 1 c ↔ ∀ a, Stable a a a c := by
  refine ⟨fun h => Cyclic.all_shifts (P := fun a => Stable a a a c) ?_ ?_ one_ne_zero h,
    fun h => h 1⟩
  · exact (move_fixed _ _ _ _).mp (stay c)
  intro a b ha hb
  rw [← move_fixed, moves, (move_fixed _ _ _ _).mpr hb, (move_fixed _ _ _ _).mpr ha]

end Layers

end Lec
