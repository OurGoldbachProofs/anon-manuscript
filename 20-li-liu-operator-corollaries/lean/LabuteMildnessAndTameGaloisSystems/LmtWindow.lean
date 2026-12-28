import LabuteMildnessAndTameGaloisSystems.LmtInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem short_chebotarev {p D n N : ℕ} {S : Finset ℕ} {C : ℕ → Prop} {η : ℝ}
    (prime : EffectiveGRHChebotarevTame p S D n C) (hη : 0 < η)
    (cap : (4 * Real.log D + 5 / 2 * n + 5)^2 ≤ (N : ℝ)^η) :
    ∃ q, q ∉ S ∧ C q ∧ TameSupport p {q} ∧ ShortWindow N η q := by
  obtain ⟨q,hq,hp,ne,e,k,b⟩ := prime
  exact ⟨q,ne,k,⟨by simpa using Ne.symm hp,by simpa using And.intro hq e⟩,hη,b.trans cap⟩

theorem enlarge_support {p q : ℕ} {S : Finset ℕ} (h : TameSupport p S)
    (k : TameSupport p {q}) : TameSupport p (insert q S) := by
  have z := k.2 q (Finset.mem_singleton_self q)
  refine ⟨?_,?_⟩
  · simp only [Finset.mem_insert]
    exact fun e => e.elim (fun he => k.1 (Finset.mem_singleton.mpr he)) h.1
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|e
    · exact z
    · exact h.2 t e

end LabuteMildnessAndTameGaloisSystems

end
