import LabuteMildnessAndTameGaloisSystems.LmtCutSystem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def attachColumn (L : CrossData A B F) (u v : A → F) : CrossData A (Option B) F :=
  ⟨fun i j => j.elim (u i) (L.out i),fun i j => j.elim (v i) (L.back i)⟩

def Visible (L : CrossData A B F) : Prop :=
  ∀ y, Balance L 0 y → y = 0

def Omitted (L : CrossData A B F) : Prop :=
  ∃ v, ∀ y, ¬ Balance L v y

theorem attached_equations (L : CrossData A B F) (u v x : A → F) (y : B → F) (z : F) :
    Balance (attachColumn L u v) x (fun j => j.elim z y) ↔
    Balance L x y ∧ ∀ i, u i * x i = v i * z := by
  constructor
  · exact fun h => ⟨fun i j => h i (some j),fun i => h i none⟩
  · rintro ⟨h,k⟩ i (_|j)
    · exact k i
    · exact h i j

theorem visible_of_attach (L : CrossData A B F) (u v : A → F)
    (h : Rigid (attachColumn L u v)) : Visible L := by
  intro y hy
  have z := (h 0 _ ((attached_equations L u v 0 y 0).mpr ⟨hy,by simp⟩)).2
  exact funext fun j => congrFun z (some j)

end LabuteMildnessAndTameGaloisSystems

end
