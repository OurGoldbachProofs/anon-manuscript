import CaccettaHaggkvistFlagAlgebraSystems.ChcIndSquare
import CaccettaHaggkvistFlagAlgebraSystems.ChcIndReturn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Square

variable {n : ℕ}

/-- The natural ranking violates only arcs from the last bag to the first. -/
def rank (u : Vertex n) : ℕ := u.1.val * n + u.2.val

def wrap (x : Fin n × Fin n) : Vertex n × Vertex n := ((3,x.1),(0,x.2))

theorem violations_wrap (n : ℕ) :
    violations (arc (n := n)) rank ⊆ Finset.univ.image wrap := by
  rintro ⟨u,v⟩ hp
  obtain ⟨e,hle⟩ := mem_violations.mp hp
  unfold rank at hle
  have hn : ¬ u.1.val < v.1.val := by
    intro he
    have hs := Nat.mul_le_mul_right n he
    rw [Nat.succ_mul] at hs
    omega
  rcases e with he | ⟨he,ht⟩
  · have hu : u.1 = 3 := Fin.ext (by change u.1.val = 3; omega)
    have hv : v.1 = 0 := Fin.ext (by change v.1.val = 0; omega)
    exact Finset.mem_image.mpr ⟨(u.2,v.2),Finset.mem_univ _,
      Prod.ext (Prod.ext hu.symm rfl) (Prod.ext hv.symm rfl)⟩
  · rw [he] at hle
    omega

theorem beta_upper (n : ℕ) : beta (arc (n := n)) ≤ n^2 := by
  have h := (beta_le_card (violations_feedback (arc (n := n)) rank)).trans
    ((Finset.card_le_card (violations_wrap n)).trans Finset.card_image_le)
  simpa [Fintype.card_prod,sq] using h

/-- Each of the n² cycles is labelled by its coordinate in the even
bags followed by its coordinate in the odd bags. -/
def label (p : Vertex n × Vertex n) : Fin n × Fin n :=
  if p.1.1.val%2 = 0 then (p.1.2,p.2.2) else (p.2.2,p.1.2)

theorem covers_labels {E : Finset (Vertex n × Vertex n)} (h : Feedback arc E) :
    Finset.univ ⊆ E.image label := by
  rintro ⟨x,y⟩ _
  by_contra hn
  have no (p : Vertex n × Vertex n) (he : label p = (x,y)) : p ∉ E :=
    fun hp => hn (Finset.mem_image.mpr ⟨p,hp,he⟩)
  apply h.2 4
  apply IndTwo.four_return (v := (0,x)) (b := (1,y)) (s := (2,x)) (c := (3,y)) (le_refl _)
  · exact ⟨Or.inl (by simp),no _ (by simp [label])⟩
  · exact ⟨Or.inl (by simp),no _ (by simp [label])⟩
  · exact ⟨Or.inl (by simp),no _ (by simp [label])⟩
  · exact ⟨Or.inl (by simp),no _ (by simp [label])⟩

theorem beta_lower (n : ℕ) : n^2 ≤ beta (arc (n := n)) := by
  obtain ⟨E,hE,he⟩ := beta_attained (arc (n := n))
  have h := (Finset.card_le_card (covers_labels hE)).trans Finset.card_image_le
  simpa [Fintype.card_prod,sq,he] using h

theorem beta_exact (n : ℕ) : beta (arc (n := n)) = n^2 :=
  le_antisymm (beta_upper n) (beta_lower n)

theorem sharp (n : ℕ) : 2 * beta (arc (n := n)) = gamma (arc (n := n)) := by
  rw [beta_exact,gamma_exact]

theorem one_third_fails (hn : 0 < n) :
    gamma (arc (n := n)) < 3 * beta (arc (n := n)) := by
  rw [beta_exact,gamma_exact]
  have hp := Nat.pow_pos hn (n := 2)
  omega

end Square

end Chc
