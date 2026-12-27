import SerreConjectureIITrialityAndExceptional.SctNullPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.SymCompAlgebra

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


def Hyperbolic : Prop :=
  ∃ U W : Submodule K V, IsCompl U W ∧ (∀ x ∈ U, S.n x = 0) ∧ (∀ y ∈ W, S.n y = 0)

theorem hyperbolic_of_isotropic (h : S.Isotropic) : S.Hyperbolic := by
  obtain ⟨x,y,hx,hy,hxy⟩ := S.nullPair h
  refine ⟨LinearMap.range (S.leftMap x), LinearMap.range (S.leftMap y), ⟨?_,?_⟩,?_,?_⟩
  · rw [Submodule.disjoint_def]
    rintro v ⟨u,hu⟩ ⟨w,hw⟩
    change S.mul x u = v at hu
    change S.mul y w = v at hw
    have a : S.mul v x = 0 := by rw [← hu, S.left, hx, zero_smul]
    have b : S.mul v y = 0 := by rw [← hw, S.left, hy, zero_smul]
    have t := S.polarRight x v y
    rw [a, b, hxy, one_smul, show S.mul x 0 = 0 from map_zero (S.leftMap x),
      show S.mul y 0 = 0 from map_zero (S.leftMap y), zero_add] at t
    exact t.symm
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have t := S.polarRight x v y
    rw [hxy, one_smul] at t
    exact Submodule.mem_sup.mpr ⟨_,⟨S.mul v y,rfl⟩,_,⟨S.mul v x,rfl⟩,t⟩
  · rintro _ ⟨v,rfl⟩
    change S.n (S.mul x v) = 0
    rw [S.comp, hx, zero_mul]
  · rintro _ ⟨v,rfl⟩
    change S.n (S.mul y v) = 0
    rw [S.comp, hy, zero_mul]

theorem isotropic_iff [Nontrivial V] : S.Isotropic ↔ S.Hyperbolic := by
  refine ⟨S.hyperbolic_of_isotropic, ?_⟩
  rintro ⟨U,W,h,hu,hw⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ U ⊔ W by rw [h.sup_eq_top]; exact Submodule.mem_top)
  by_cases e : x = 0
  · rw [e, zero_add] at hv
    exact ⟨y,hv,hw y hy⟩
  exact ⟨x,e,hu x hx⟩

end SerreConjectureIITrialityAndExceptional.SymCompAlgebra
