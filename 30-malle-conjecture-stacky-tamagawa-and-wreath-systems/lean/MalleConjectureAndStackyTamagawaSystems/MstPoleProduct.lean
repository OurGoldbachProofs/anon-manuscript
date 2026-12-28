import MalleConjectureAndStackyTamagawaSystems.MstPoleLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {F G : ℝ → ℝ} {a c d : ℝ} {b e : ℕ}

theorem poleLimitMul (hf : poleLimit F a b c) (hg : poleLimit G a e d) :
    poleLimit (fun x => F x * G x) a (b+e) (c*d) := by
  unfold poleLimit at *
  convert hf.mul hg using 1
  funext h
  rw [pow_add]
  ring

theorem poleOrderMul (hf : poleOrder F a b) (hg : poleOrder G a e) :
    poleOrder (fun x => F x * G x) a (b+e) := by
  obtain ⟨u,hu,h₁⟩ := hf
  obtain ⟨v,hv,h₂⟩ := hg
  exact ⟨_,mul_pos hu hv,poleLimitMul h₁ h₂⟩

theorem regularFactor (hf : poleLimit F a b c) (hg : ContinuousAt G a) :
    poleLimit (fun x => F x * G x) a b (c * G a) :=
  poleLimitMul hf (regularLimit hg)

end MalleConjectureAndStackyTamagawaSystems
