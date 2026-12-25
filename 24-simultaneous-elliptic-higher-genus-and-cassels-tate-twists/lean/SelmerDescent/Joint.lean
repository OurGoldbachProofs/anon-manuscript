import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Joint
open Module LinearMap
noncomputable section

variable {X I : Type} (D : I → X → F)
def image (D : I → X → F) := Submodule.span F (Set.range fun x i => D i x)

lemma evaluate (z : I → F) (h : z ∈ image D) :
    ∃ φ : Dual F (X → F), ∀ i, φ (D i) = z i := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨LinearMap.proj x,fun _ => rfl⟩
  | zero => exact ⟨0,fun _ => rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨φ,hφ⟩ := hx
    obtain ⟨ψ,hψ⟩ := hy
    exact ⟨φ+ψ,fun i => by simp [hφ,hψ]⟩
  | smul c _ _ hx =>
    obtain ⟨φ,hφ⟩ := hx
    exact ⟨c • φ,fun i => by simp [hφ]⟩

lemma single_sum {J : Type} [Fintype J] [DecidableEq J] (v : J → F) (φ : Dual F (J → F)) :
    φ v = ∑ i, v i * φ (Pi.single i 1) := by
  conv_lhs => arg 2; rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Pi.single i (v i) = v i • (Pi.single i 1 : J → F) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [e,map_smul,smul_eq_mul]

variable [Fintype X]

theorem member (z : I → F) :
    z ∈ image D ↔ ∃ φ : Dual F (X → F), ∀ i, φ (D i) = z i := by
  classical
  refine ⟨evaluate D z,?_⟩
  rintro ⟨φ,h⟩
  have e : z = ∑ x, φ (Pi.single x 1) • (fun i => D i x) := by
    ext i
    rw [← h, single_sum,Finset.sum_apply]
    simp [mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun x _ =>
    (image D).smul_mem _ (Submodule.subset_span ⟨x,rfl⟩)

variable [Fintype I]

theorem independent : image D = ⊤ ↔ LinearIndependent F D := by
  classical
  let L := Fintype.linearCombination F D
  have e (i : I) : L (Pi.single i 1) = D i := by
    simp [L,Fintype.linearCombination_apply,Pi.single_apply]
  rw [linearIndependent_iff_injective_fintypeLinearCombination,← dualMap_surjective_iff]
  constructor
  · intro h ψ
    obtain ⟨φ,hφ⟩ := (member D (fun i => ψ (Pi.single i 1))).mp (by rw [h]; trivial)
    refine ⟨φ,LinearMap.ext fun v => ?_⟩
    change L.dualMap φ v = ψ v
    rw [single_sum v _,single_sum v ψ]
    exact Finset.sum_congr rfl fun i _ => by rw [dualMap_apply,e,hφ]
  intro h
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨φ,hφ⟩ := h (Fintype.linearCombination F z)
  apply (member D z).mpr
  refine ⟨φ,fun i => ?_⟩
  have eq := DFunLike.congr_fun hφ (Pi.single i 1)
  change φ (L (Pi.single i 1)) = _ at eq
  simpa [e,Fintype.linearCombination_apply,Pi.single_apply] using eq

theorem pair {f g : X → F} (hf : f ≠ 0) (hg : g ≠ 0) (hne : f ≠ g) (u v : F) :
    ∃ φ : Dual F (X → F), φ f = u ∧ φ g = v := by
  have full : image ![f,g] = ⊤ := by
    rw [independent,linearIndependent_iff_injective_fintypeLinearCombination,
      ← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro z hz
    rw [mem_ker,Fintype.linearCombination_apply,Fin.sum_univ_two] at hz
    change z 0 • f + z 1 • g = 0 at hz
    rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (z 0) with a|a <;>
      rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (z 1) with b|b
    · exact show z = 0 by funext i; fin_cases i <;> assumption
    · exact (hg (by simpa [a,b] using hz)).elim
    · exact (hf (by simpa [a,b] using hz)).elim
    · have h : f+g = 0 := by simpa [a,b] using hz
      exact (hne ((eq_neg_of_add_eq_zero_left h).trans (show -g = g by ext; simp [CharTwo.neg_eq]))).elim
  obtain ⟨φ,h⟩ := evaluate ![f,g] ![u,v] (by rw [full]; trivial)
  exact ⟨φ,h 0,h 1⟩

theorem parity_lock {f g h : X → F} (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (rel : f + g + h = 0) (z : Fin 3 → F) :
    z ∈ image ![f,g,h] ↔ z 0 + z 1 + z 2 = 0 := by
  have he := (eq_neg_of_add_eq_zero_right rel).trans (show -(f+g) = f+g by ext; simp [CharTwo.neg_eq])
  have ne : f ≠ g := by
    rintro rfl
    exact hh (he.trans (by ext x; simp [twice]))
  rw [member]
  constructor
  · rintro ⟨φ,hφ⟩
    rw [← hφ,← hφ,← hφ]
    exact (show φ f + φ g + φ h = 0 by rw [← map_add,← map_add,rel,map_zero])
  intro hz
  obtain ⟨φ,u,v⟩ := pair hf hg ne (z 0) (z 1)
  refine ⟨φ,fun i => ?_⟩
  fin_cases i
  · exact u
  · exact v
  · change φ h = z 2
    rw [he,map_add,u,v]
    exact (eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)

end
end SelmerDescent.Joint
