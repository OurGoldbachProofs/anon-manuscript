import TwistCompatibility.Elliptic.Global

noncomputable section
namespace TwistCompatibility.Elliptic.Restoration
open TwistCompatibility.Upstream.Graph (Data)
open Boundary (V F form)
variable {k : ℕ} {D : Data F k} {f : Fin k → F}

abbrev Menu (D : Data F k) := ∀ i, F → Rule (D.e i)
variable (P : Menu D)

def installed (S : Finset (Fin k)) (z : Fin k → F) : Rules D :=
  fun i => if i ∈ S then P i (z i) else units (D.e i)

def Avoid (D : Data F k) (f : Fin k → F) (U : Submodule F V) (R : Rules D) : Prop :=
  ∀ x ∈ sol D f R, out D f x ∈ U → x = 0

theorem avoids_defect {U : Submodule F V} {R : Rules D} (h : Avoid D f U R) :
    defect D f R = 0 := by
  have hz : sol D f R ⊓ LinearMap.ker (out D f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact h x hx.1 (by rw [LinearMap.mem_ker.mp hx.2]; exact U.zero_mem)
  rw [defect,hz,finrank_bot]

theorem avoids_vec {U : Submodule F V} {R : Rules D} (h : Avoid D f U R)
    {y : V} (hy : y ∈ U) (hne : y ≠ 0) : y ∉ image D f R := by
  rintro ⟨x,hx,rfl⟩
  exact hne (by rw [h x hx hy,map_zero])

variable {S : Finset (Fin k)} {z : Fin k → F} {i : Fin k} {U : Submodule F V}

theorem other (b : F) {j : Fin k} (hj : j ≠ i) :
    installed P (insert i S) (Function.update z i b) j = installed P S z j := by
  simp [installed,hj]

theorem atSite (b : F) :
    installed P (insert i S) (Function.update z i b) i = P i b := by
  simp [installed]

theorem failure (hi : i ∉ S) (h : Avoid D f U (installed P S z)) (b : F)
    (hn : ¬Avoid D f U (installed P (insert i S) (Function.update z i b))) :
    ∃ x, out D f x ∈ U ∧ (P i b).test (loc D f i x) = 0 ∧ (loc D f i x).1 ≠ 0 ∧
      ∀ j, j ≠ i → (installed P S z j).test (loc D f j x) = 0 := by
  unfold Avoid at hn
  push Not at hn
  obtain ⟨x,hx,hu,hne⟩ := hn
  have hm := (sol_iff _ _ _ _).mp hx
  have ho : ∀ j, j ≠ i → (installed P S z j).test (loc D f j x) = 0 := by
    intro j hj
    rw [← other (S:=S) (z:=z) P b hj]
    exact hm j
  refine ⟨x,hu,by simpa only [atSite] using hm i,?_,ho⟩
  intro hh
  apply hne
  refine h _ ((sol_iff _ _ _ _).mpr ?_) hu
  intro j
  by_cases he : j = i
  · subst j
    rw [installed,ite_eq_right hi]
    exact hh
  exact ho j he

theorem restoreStep (hi : i ∉ S) (h : Avoid D f U (installed P S z))
    (hu : ∀ a ∈ U, ∀ b ∈ U, form a b = 0) (he : Exchange (P i)) :
    ∃ b, Avoid D f U (installed P (insert i S) (Function.update z i b)) := by
  by_contra! hn
  obtain ⟨x,hx,px,nx,ox⟩ := failure P hi h 0 (hn 0)
  obtain ⟨y,hy,py,ny,oy⟩ := failure P hi h 1 (hn 1)
  have hh := (reciprocity D f x y).trans (hu _ hx _ hy)
  rw [Finset.sum_eq_single i (fun j _ hj =>
    (installed P S z j).iso _ _ (ox j hj) (oy j hj)) (by simp)] at hh
  obtain ⟨hv,hd⟩ := he _ _ px py nx ny hh
  have ht : x+y ∈ sol D f (installed P S z) := by
    apply (sol_iff _ _ _ _).mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [installed,ite_eq_right hi,map_add]
      change (loc D f i x).1 + (loc D f i y).1 = 0
      rw [hv,CharTwo.add_self_eq_zero]
    rw [map_add,map_add,ox _ hj,oy _ hj,add_zero]
  have hz : y + y = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using
      congrArg (fun a : F => a • y) (CharTwo.add_self_eq_zero (1:F))
  exact hd (congrArg (loc D f i) (add_right_cancel
    ((h _ ht (by rw [map_add]; exact U.add_mem hx hy)).trans hz.symm)))

theorem restore (h : Avoid D f U (installed P S z))
    (hu : ∀ a ∈ U, ∀ b ∈ U, form a b = 0) (he : ∀ i ∉ S, Exchange (P i)) :
    ∃ w : Fin k → F, Avoid D f U (fun i => P i (w i)) := by
  have aux (Q : Finset (Fin k)) : ∃ w, Avoid D f U (installed P (Q ∪ S) w) := by
    induction Q using Finset.induction_on with
    | empty => exact ⟨z,by simpa using h⟩
    | @insert i Q _ ih =>
      obtain ⟨w,hw⟩ := ih
      rw [Finset.insert_union]
      by_cases hi : i ∈ Q ∪ S
      · exact ⟨w,by rwa [Finset.insert_eq_of_mem hi]⟩
      obtain ⟨b,hb⟩ := restoreStep P hi hw hu (he i (fun h' => hi (Finset.mem_union_right _ h')))
      exact ⟨_,hb⟩
  obtain ⟨w,hw⟩ := aux Finset.univ
  have eq : installed P (Finset.univ ∪ S) w = fun i => P i (w i) := by ext1; simp [installed]
  exact ⟨w,eq ▸ hw⟩

end TwistCompatibility.Elliptic.Restoration
