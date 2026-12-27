import SerreUniformitySiegelAndNonSplitCartan.SusSFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K : Type*} [Field K]

def torus (d : K) : Quad K →ₗ[K] Quad K where
  toFun x := (d * x.1, x.2.1, x.2.2.1, d⁻¹ * x.2.2.2)
  map_add' := by intros; ext <;> simp [mul_add]
  map_smul' := by intros; ext <;> simp <;> ring

theorem torusInside {d : K} (hd : d ≠ 0) : klingen (torus d) := by
  constructor
  · intro x y
    simp [torus, altFour]
    field_simp
  · exact ⟨d, by ext <;> simp [torus, eA]⟩

theorem lastEigen {T : Quad K →ₗ[K] Quad K} (h : commutesKlingen T)
    {d : K} (hd : d ≠ 0) (hs : d ^ 2 ≠ 1) :
    T eD = (T eD).2.2.2 • eD := by
  have hTor := h (torus d) (torusInside hd) eD
  have he : torus d eD = d⁻¹ • eD := by ext <;> simp [eD, torus]
  rw [he, map_smul] at hTor
  have hdi : d⁻¹ ≠ d := by
    intro hh
    exact hs (by rw [sq]; exact (congrArg (fun x => x * d) hh.symm).trans (inv_mul_cancel₀ hd))
  have hne : d⁻¹ ≠ 1 := by
    simpa using (show d ≠ 1 by intro he'; apply hs; rw [he', one_pow])
  have h1 := congrArg Prod.fst hTor
  have h2 := congrArg (fun x => x.2.1) hTor
  have h3 := congrArg (fun x => x.2.2.1) hTor
  simp [torus] at h1 h2 h3
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [show (T eD).2.2.2 • eD = ((0,0,0,(T eD).2.2.2) : Quad K) by ext <;> simp [eD]]
    exact h1.resolve_left hdi
  · rw [show (T eD).2.2.2 • eD = ((0,0,0,(T eD).2.2.2) : Quad K) by ext <;> simp [eD]]
    exact (mul_eq_zero.mp (show (d⁻¹ - 1) * (T eD).2.1 = 0 by
      rw [sub_mul, one_mul, h2, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  · rw [show (T eD).2.2.2 • eD = ((0,0,0,(T eD).2.2.2) : Quad K) by ext <;> simp [eD]]
    exact (mul_eq_zero.mp (show (d⁻¹ - 1) * (T eD).2.2.1 = 0 by
      rw [sub_mul, one_mul, h3, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  · simp [eD]

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
