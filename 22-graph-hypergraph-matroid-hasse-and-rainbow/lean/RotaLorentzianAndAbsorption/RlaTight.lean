import RotaLorentzianAndAbsorption.RlaMatroid
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E : Type} [DecidableEq E] [Fintype E] (M : RankMat E)

def Whole (z : ℚ) : Prop := ∃ a : ℤ, (a : ℚ) = z

def Tight (x : E → ℚ) (S : Finset E) : Prop := ∑ e ∈ S, x e = (M.r S : ℚ)

def Admissible (x : E → ℚ) : Prop :=
  Tight M x Finset.univ ∧ ∀ S : Finset E, ∑ e ∈ S, x e ≤ (M.r S : ℚ)

noncomputable def bin (f : E → ℚ) (e : E) : Finset E := by
  classical
  exact Finset.univ.filter fun y => ∀ S, Tight M f S → e ∈ S → y ∈ S

variable {x : E → ℚ} {A B : Finset E}

omit [Fintype E] [DecidableEq E] in
theorem emptyTight (x : E → ℚ) : Tight M x ∅ := by
  have h := M.bound ∅
  simp at h
  simp [Tight, h]

theorem uncross (hx : Admissible M x) (ha : Tight M x A) (hb : Tight M x B) :
    Tight M x (A ∩ B) ∧ Tight M x (A ∪ B) := by
  have hs : (M.r (A ∩ B) : ℚ) + M.r (A ∪ B) ≤ (M.r A : ℚ) + M.r B := by
    exact_mod_cast M.submod A B
  have he := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := x)
  have h₁ := hx.2 (A ∩ B)
  have h₂ := hx.2 (A ∪ B)
  unfold Tight at *
  constructor <;> linarith only [hs, ha, hb, he, h₁, h₂]

theorem binMem (x : E → ℚ) (e y : E) :
    y ∈ bin M x e ↔ ∀ S, Tight M x S → e ∈ S → y ∈ S := by
  classical
  simp [bin]

theorem binSelf (x : E → ℚ) (e : E) : e ∈ bin M x e :=
  (binMem M x e e).mpr fun _ _ h => h

theorem binTight (hx : Admissible M x) (e : E) : Tight M x (bin M x e) := by
  classical
  let F := (Finset.univ : Finset (Finset E)).filter fun S => Tight M x S ∧ e ∈ S
  have mem : ∀ S, S ∈ F ↔ Tight M x S ∧ e ∈ S := by simp [F]
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image F Finset.card
    ⟨Finset.univ,(mem _).mpr ⟨hx.1,Finset.mem_univ _⟩⟩
  obtain ⟨ht,he⟩ := (mem _).mp hA
  suffices bin M x e = A by rwa [this]
  refine Finset.Subset.antisymm (fun y hy => (binMem M x e y).mp hy A ht he) ?_
  intro y hy
  apply (binMem M x e y).mpr
  intro B hb hbe
  have hsub := hmin (A ∩ B) ((mem _).mpr ⟨(uncross M hx ht hb).1,Finset.mem_inter.mpr ⟨he,hbe⟩⟩)
  have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hsub
  exact (Finset.mem_inter.mp (show y ∈ A ∩ B by rwa [heq])).2

theorem sameBin (hx : Admissible M x) (e y : E) :
    bin M x y = bin M x e ↔ y ∈ bin M x e ∧ e ∈ bin M x y := by
  constructor
  · intro h
    exact ⟨h ▸ binSelf M x y, h.symm ▸ binSelf M x e⟩
  rintro ⟨hy,he⟩
  exact Finset.Subset.antisymm
    (fun z hz => (binMem M x y z).mp hz _ (binTight M hx e) hy)
    (fun z hz => (binMem M x e z).mp hz _ (binTight M hx y) he)

theorem binMass (hx : Admissible M x) (e : E) :
    Whole (∑ y : E with bin M x y = bin M x e, x y) := by
  classical
  let F := (Finset.univ : Finset (Finset E)).filter fun S => Tight M x S ∧ e ∉ S
  have mem : ∀ S, S ∈ F ↔ Tight M x S ∧ e ∉ S := by simp [F]
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image F Finset.card
    ⟨∅,(mem _).mpr ⟨emptyTight M x,by simp⟩⟩
  obtain ⟨ht,he⟩ := (mem _).mp hA
  have heq : (Finset.univ.filter fun y => bin M x y = bin M x e) =
      bin M x e \ (bin M x e ∩ A) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBin M hx, Finset.mem_sdiff,
      Finset.mem_inter]
    refine ⟨fun h => ⟨h.1,fun h' => he ((binMem M x y e).mp h.2 A ht h'.2)⟩, ?_⟩
    rintro ⟨hy,hn⟩
    refine ⟨hy, ?_⟩
    by_contra hab
    have hu := hmax (A ∪ bin M x y) ((mem _).mpr
      ⟨(uncross M hx ht (binTight M hx y)).2, by simp [he,hab]⟩)
    have hsub := Finset.eq_of_subset_of_card_le Finset.subset_union_left hu
    exact hn ⟨hy, by rw [hsub]; exact Finset.mem_union_right _ (binSelf M x y)⟩
  rw [heq, Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
    show ∑ y ∈ bin M x e, x y = _ from binTight M hx e,
    show ∑ y ∈ bin M x e ∩ A, x y = _ from (uncross M hx (binTight M hx e) ht).1]
  exact ⟨(M.r (bin M x e) : ℤ) - M.r (bin M x e ∩ A), by simp⟩

theorem unitBounds (hx : Admissible M x) (e : E) : 0 ≤ x e ∧ x e ≤ 1 := by
  have h₁ := hx.2 (Finset.univ.erase e)
  have h₂ : (M.r (Finset.univ.erase e) : ℚ) ≤ M.r Finset.univ := by
    exact_mod_cast M.mono (Finset.subset_univ (Finset.univ.erase e))
  have he := Finset.sum_erase_add Finset.univ x (Finset.mem_univ e)
  have ht := hx.1
  unfold Tight at ht
  have h₃ := hx.2 {e}
  have h₄ : (M.r {e} : ℚ) ≤ 1 := by exact_mod_cast (show M.r {e} ≤ 1 by simpa using M.bound {e})
  rw [Finset.sum_singleton] at h₃
  exact ⟨by linarith only [h₁,h₂,he,ht], h₃.trans h₄⟩

end RotaLorentzianAndAbsorption
