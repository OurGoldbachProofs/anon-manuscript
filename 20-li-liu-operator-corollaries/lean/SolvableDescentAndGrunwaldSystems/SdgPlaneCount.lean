import SolvableDescentAndGrunwaldSystems.SdgRowCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

abbrev planeSeven := Fin 7 → shortRow 7

def fullColumn (i : Fin 7) (p : planeSeven) : Prop := ∀ j, (p j).val i = true

noncomputable def excluded (i : Fin 7) : Finset planeSeven := by
  classical
  exact Finset.univ.filter (fullColumn i)

theorem excluded_iff (i : Fin 7) (p : planeSeven) : p ∈ excluded i ↔ fullColumn i p := by
  classical
  simp [excluded]

attribute [local irreducible] excluded

theorem first_column_size (i : Fin 7) (e : shortRow 6 → shortRow 7)
    (he : Function.Injective e) (hi : ∀ a, (e a).val i = true) :
    63^7 ≤ (excluded i).card := by
  let F : (Fin 7 → shortRow 6) → ↥(excluded i) :=
    fun v => ⟨fun j => e (v j),(excluded_iff i (fun j => e (v j))).mpr (fun j => hi (v j))⟩
  have hf : Function.Injective F := by
    intro v w h
    exact funext fun j => he (congrArg (fun p : ↥(excluded i) => p.val j) h)
  have h := Fintype.card_le_of_injective F hf
  rw [Fintype.card_fun,Fintype.card_fin,shortRow_size,Fintype.card_coe] at h
  exact h

theorem both_columns_bound : (excluded 0 ∩ excluded 1).card ≤ 32^7 := by
  let F : ↥(excluded 0 ∩ excluded 1) → Fin 7 → Fin 5 → Bool :=
    fun p j i => (p.val j).val i.succ.succ
  have hf : Function.Injective F := by
    intro v w h
    obtain ⟨u₀,u₁⟩ := Finset.mem_inter.mp (show v.val ∈ excluded 0 ∩ excluded 1 from v.property)
    obtain ⟨v₀,v₁⟩ := Finset.mem_inter.mp (show w.val ∈ excluded 0 ∩ excluded 1 from w.property)
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact ((excluded_iff _ _).mp u₀ j).trans ((excluded_iff _ _).mp v₀ j).symm
    | succ t =>
      cases t using Fin.cases with
      | zero => exact ((excluded_iff _ _).mp u₁ j).trans ((excluded_iff _ _).mp v₁ j).symm
      | succ s => exact congrFun (congrFun h j) s
  have h := Fintype.card_le_of_injective F hf
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  exact h

end SolvableDescentAndGrunwaldSystems
