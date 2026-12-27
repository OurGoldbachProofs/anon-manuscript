import TuzaTriangleTransversal.TttFractional
import TuzaTriangleTransversal.TttExtremal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] [Fintype V]

theorem uniform_fraction {F : Family (Edge V)} (hf : Triangles F)
    {d : ℕ} (hd : 0 < d) (h : ∀ e ∈ supp F, (F.filter (e ∈ ·)).card = d) :
    nuStar F = F.card / (d : ℝ) ∧ tauStar F = F.card / (d : ℝ) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  let f := fun _ : Finset (Edge V) => (d : ℝ)⁻¹
  have pf : FractionalPacking F f := by
    refine ⟨fun _ _ => (inv_pos.mpr hp).le,?_⟩
    intro e
    rw [load,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    by_cases he : e ∈ supp F
    · rw [h e he,mul_inv_cancel₀ hp.ne']
    · have eq : F.filter (e ∈ ·) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun _ ht he' => he (part_supp ht he'))
      simp [eq]
  have hi : (F.card : ℝ) / d ≤ tauStar F := by
    apply le_csInf (cover_values_ne hf.proper)
    rintro _ ⟨g,hg,rfl⟩
    simpa [f,div_eq_mul_inv] using weak_duality pf hg
  let g := fun e => if e ∈ supp F then (1 : ℝ)/3 else 0
  have pg : FractionalCover F g := by
    refine ⟨fun _ => by unfold g; split <;> norm_num,?_⟩
    intro t ht
    unfold g
    rw [Finset.sum_ite_mem _ _ (fun _ => (1 : ℝ)/3),Finset.inter_eq_left.mpr (part_supp ht),
      Finset.sum_const,nsmul_eq_mul,(hf t ht).size]
    norm_num
  have hc : (supp F).card * d = F.card * 3 := by
    rw [← Finset.sum_card_inter h]
    exact Finset.sum_const_nat (fun t ht => by
      rw [Finset.inter_eq_right.mpr (part_supp ht),(hf t ht).size])
  have hu : tauStar F ≤ (F.card : ℝ) / d := by
    refine (star_le_cover pg).trans ?_
    unfold g
    rw [Finset.sum_ite_mem _ _ (fun _ => (1 : ℝ)/3),Finset.univ_inter,Finset.sum_const,
      nsmul_eq_mul,le_div_iff₀ hp]
    have he : ((supp F).card : ℝ) * d = (F.card : ℝ) * 3 := by exact_mod_cast hc
    linarith
  rw [strong_duality hf.proper]
  exact ⟨hu.antisymm hi,hu.antisymm hi⟩

theorem four_wall : nu four = 1 ∧ nuStar four = 2 ∧ tauStar four = 2 ∧ tau four = 2 := by
  have hf : Triangles four := four_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 4))
  have he := uniform_fraction hf (by decide : 0 < 2) four_degree
  rw [show four.card = 4 by decide] at he
  norm_num at he
  exact ⟨four_exact.1,he.1,he.2,four_exact.2⟩

theorem five_wall : nu five = 2 ∧ nuStar five = 10/3 ∧ tauStar five = 10/3 ∧ tau five = 4 := by
  have hf : Triangles five := five_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 5))
  have he := uniform_fraction hf (by decide : 0 < 3) five_degree
  rw [show five.card = 10 by decide] at he
  push_cast at he
  exact ⟨five_exact.1,he.1,he.2,five_exact.2⟩

theorem greedy_wall :
    ∃ P ⊆ four, Packs P ∧ P.card = nu four ∧ Hits (supp P) four ∧
      ∀ C ⊆ supp P, Hits C four → C.card = 3 * nu four := by
  let t : Finset (Edge (Fin 4)) := face 0 1 2
  have ht : t ∈ four := by simp [t,four]
  have sp := Finset.singleton_subset_iff.mpr ht
  have pp : Packs {t} := by simp [Packs]
  have hf : Triangles four := four_eq.symm ▸ graph_tri (⊤ : SimpleGraph (Fin 4))
  have eq : ({t} : Family _).card = nu four := by simp [four_exact.1]
  refine ⟨{t},sp,pp,eq,maximum_hits hf.proper sp pp eq,?_⟩
  intro C hs hc
  have hx : C = t := by
    simp only [supp,Finset.singleton_biUnion,id_eq] at hs
    apply Finset.Subset.antisymm hs
    have h₁ := hc (face 0 1 3) (by simp [four])
    have h₂ := hc (face 0 2 3) (by simp [four])
    have h₃ := hc (face 1 2 3) (by simp [four])
    have ha : s(0,3) ∉ C := fun h => (by decide : s(0,3) ∉ face (0 : Fin 4) 1 2) (hs h)
    have hb : s(1,3) ∉ C := fun h => (by decide : s(1,3) ∉ face (0 : Fin 4) 1 2) (hs h)
    have hd : s(2,3) ∉ C := fun h => (by decide : s(2,3) ∉ face (0 : Fin 4) 1 2) (hs h)
    simp only [Finset.not_disjoint_iff] at h₁ h₂ h₃
    simp [face,t,Finset.insert_subset_iff,ha,hb,hd] at h₁ h₂ h₃ ⊢
    exact ⟨h₁,h₂,h₃⟩
  rw [hx,(hf t ht).size,four_exact.1]

end TuzaTriangleTransversal
