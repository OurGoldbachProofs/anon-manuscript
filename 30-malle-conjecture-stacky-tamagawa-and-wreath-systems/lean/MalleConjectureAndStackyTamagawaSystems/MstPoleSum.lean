import MalleConjectureAndStackyTamagawaSystems.MstPoleComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {F G : ℝ → ℝ} {a c d : ℝ} {b e : ℕ}

theorem poleLimitAdd (hf : poleLimit F a b c) (hg : poleLimit G a b d) :
    poleLimit (fun x => F x + G x) a b (c+d) := by
  unfold poleLimit at *
  simp only [mul_add]
  exact hf.add hg

theorem higherPoleDominates (hf : poleLimit F a b c) (hg : poleLimit G a e d)
    (h : b < e) : poleLimit (fun x => F x + G x) a e d := by
  simpa using poleLimitAdd (poleLowerVanishes hf h) hg

theorem poleOrderAdd (hf : poleOrder F a b) (hg : poleOrder G a e) :
    poleOrder (fun x => F x + G x) a (max b e) := by
  obtain ⟨u,hu,h₁⟩ := hf
  obtain ⟨v,hv,h₂⟩ := hg
  rcases lt_trichotomy b e with h|rfl|h
  · rw [max_eq_right h.le]
    exact ⟨v,hv,higherPoleDominates h₁ h₂ h⟩
  · rw [max_self]
    exact ⟨_,add_pos hu hv,poleLimitAdd h₁ h₂⟩
  · rw [max_eq_left h.le]
    exact ⟨u,hu,by simpa using poleLimitAdd h₁ (poleLowerVanishes h₂ h)⟩

end MalleConjectureAndStackyTamagawaSystems
