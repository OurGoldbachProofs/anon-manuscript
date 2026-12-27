import ListEdgeColoringPfaffianAndBurnsideSystems.LecDirection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Minus


variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

def mate (i : Anti.I m) : Anti.I m := (i.1,!i.2)

theorem mate_mate (i : Anti.I m) : mate (mate i) = i := by simp [mate]

theorem mate_ne (i : Anti.I m) : i ≠ mate i := by
  intro h
  have hb : i.2 = !i.2 := congrArg Prod.snd h
  generalize i.2 = b at hb
  cases b <;> cases hb

/-- A signed matching inserted as constant offsets in the skew matrix. -/
def offset (p : ℕ) (e : Complete.Edge d) : ZMod p :=
  if ends J e true = mate (ends J e false) then Skew.eps (ends J e false).2 else 0

theorem offset_at (p : ℕ) (e : Complete.Edge d) (b : Bool) :
    MvPolynomial.C (offset J p e) * (Skew.eps b * MvPolynomial.X (ends J e (!b))) =
      if ends J e (!b) = mate (ends J e b) then Anti.base p (ends J e b) else 0 := by
  have ht : ends J e false = mate (ends J e true) ↔
      ends J e true = mate (ends J e false) := by
    constructor <;> intro h <;> rw [h, mate_mate]
  unfold offset
  split
  next h =>
    cases b
    · rw [Bool.not_false, ite_eq_left h, h]
      generalize ends J e false = z
      rcases z with ⟨j,b⟩
      cases b <;> simp [Skew.eps, Anti.base, mate]
    rw [Bool.not_true, ite_eq_left (ht.mpr h), h]
    generalize ends J e false = z
    rcases z with ⟨j,b⟩
    cases b <;> simp [Skew.eps, Anti.base, mate]
  next hn => cases b <;> simp [hn,ht]

theorem offset_base (p : ℕ) (i : Anti.I m) :
    (∑ e, MvPolynomial.C (offset J p e) * direction J p e i) = Anti.base p i := by
  let g (z : Complete.Edge d × Bool) :=
    if ends J z.1 z.2 = i ∧ ends J z.1 (!z.2) = mate i then Anti.base p i else 0
  trans ∑ z, g z
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [direction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases he : ends J e b = i
    · rw [ite_eq_left he, offset_at]
      simp only [g, he, true_and]
    simp [he,g]
  obtain ⟨z,hz,hu⟩ := arrow J (mate_ne i)
  rw [Fintype.sum_eq_single z]
  · exact ite_eq_left hz
  intro z' hne
  exact ite_eq_right (fun h => hne (hu z' h))

end Lec.Minus

