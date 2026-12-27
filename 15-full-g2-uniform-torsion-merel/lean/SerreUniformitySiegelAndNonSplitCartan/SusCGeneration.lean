import SerreUniformitySiegelAndNonSplitCartan.SusCRoots
import SerreUniformitySiegelAndNonSplitCartan.SusCBorel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

theorem lower_from_pivot {H : Subgroup (GL (Fin 2) k)}
    (h : ∀ a, root 0 1 zero_ne_one a ∈ H)
    (g : GL (Fin 2) k) (hg : g ∈ H) (hz : g.val 0 0 = 0) (c : k) :
    root 1 0 one_ne_zero c ∈ H := by
  have hd : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  simp [Matrix.det_fin_two,hz] at hd
  let b := c * g.val 0 1 / g.val 1 0
  have he : root 1 0 one_ne_zero c * g = g * root 0 1 zero_ne_one b := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, upper_entries,lower_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,hz,b]
    rw [mul_comm (g.val 1 0), div_mul_cancel₀ _ hd.2]
  exact (H.mul_mem_cancel_right hg).mp (he.symm ▸ H.mul_mem hg (h b))

theorem two_directions {H : Subgroup (GL (Fin 2) k)}
    (h : ∀ a, root 0 1 zero_ne_one a ∈ H)
    (g : GL (Fin 2) k) (hg : g ∈ H) (hz : g.val 1 0 ≠ 0) :
    SpecialLinearGroup.toGL.range ≤ H := by
  let a := - g.val 0 0 / g.val 1 0
  have hv : (root 0 1 zero_ne_one a * g).val 0 0 = 0 := by
    rw [Units.val_mul,upper_entries]
    simp [Matrix.mul_apply,Fin.sum_univ_two,a,hz]
  have hl := lower_from_pivot h _ (H.mul_mem (h a) hg) hv
  rintro _ ⟨x,rfl⟩
  apply SL2.transvection_induction (fun x => SpecialLinearGroup.toGL x ∈ H) _ _ x
  · intro i j hij c
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h c
    · exact hl c
    · exact (hij rfl).elim
  · intro x y hx hy
    rw [map_mul]
    exact H.mul_mem hx hy

theorem upper_dichotomy {p : ℕ} [Fact p.Prime] {H : Subgroup (GL (Fin 2) (ZMod p))}
    {a : ZMod p} (ha : a ≠ 0) (hm : root 0 1 zero_ne_one a ∈ H) :
    H ≤ borel (ZMod p) ∨ SpecialLinearGroup.toGL.range ≤ H := by
  by_cases e : H ≤ borel (ZMod p)
  · exact Or.inl e
  obtain ⟨g,hg,hn⟩ := Set.not_subset.mp e
  exact Or.inr (two_directions (root_span ha hm) g hg hn)

end SerreUniformitySiegelAndNonSplitCartan.Cartan
