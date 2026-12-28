import MalleConjectureAndStackyTamagawaSystems.MstPoleLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {F G : ℝ → ℝ} {a c d : ℝ} {b e : ℕ}

theorem poleLowerVanishes (hf : poleLimit F a b c) (h : b < e) :
    poleLimit F a e 0 := by
  have hi : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  unfold poleLimit at *
  have ht := (hi.pow (e-b)).mul hf
  rw [zero_pow (by omega : e-b ≠ 0), zero_mul] at ht
  convert ht using 1
  funext x
  rw [← mul_assoc,← pow_add, Nat.sub_add_cancel h.le]

theorem poleOrderUnique (hf : poleOrder F a b) (hg : poleOrder F a e) : b = e := by
  obtain ⟨u,hu,h₁⟩ := hf
  obtain ⟨v,hv,h₂⟩ := hg
  rcases lt_trichotomy b e with h|h|h
  · exact False.elim (hv.ne' (tendsto_nhds_unique h₂ (poleLowerVanishes h₁ h)))
  · exact h
  · exact False.elim (hu.ne' (tendsto_nhds_unique h₁ (poleLowerVanishes h₂ h)))

end MalleConjectureAndStackyTamagawaSystems
