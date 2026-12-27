import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbMatrixAtlas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cyclic

open TensorProduct MulOpposite
abbrev Grid := Fin 3 × Fin 3
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {w : R}
abbrev Bimod (R A : Type*) [CommRing R] [Ring A] [Algebra R A] := A ⊗[R] Aᵐᵒᵖ
abbrev act (R A : Type*) [CommRing R] [Ring A] [Algebra R A] := AlgHom.mulLeftRight R A

def select (w u : R) (i : Fin 3) (t : Bimod R A) : Bimod R A :=
  u • (1+w^(3-i.val) • t+(w^(3-i.val))^2 • (t*t))

theorem orthogonal {u : R} (h : w^2+w+1=0) (hu : u*3=1) (i j : Fin 3) :
    u*(1+w^(3-i.val)*w^j.val+(w^(3-i.val))^2*(w^j.val*w^j.val)) =
      if j=i then 1 else 0 := by
  have hw := unity h
  fin_cases i <;> fin_cases j <;> norm_num <;> grind

theorem selection {u : R} (h : w^2+w+1=0) (hu : u*3=1) (i j : Fin 3)
    (t : Bimod R A) (x : A) (e : act R A t x=w^j.val • x) :
    act R A (select w u i t) x=if j=i then x else 0 := by
  have a := congrArg (fun r : R => r • x) (orthogonal h hu i j)
  simp only [select,map_smul,map_add,map_one,map_mul,LinearMap.smul_apply,
    LinearMap.add_apply,one_apply_eq_self,mul_apply_eq_comp,e,map_smul,smul_smul]
  split_ifs at * <;> simpa [mul_smul,add_smul] using a

theorem projectors (h : w^2+w+1=0) (ht : IsUnit (3:R)) (v : Grid → A)
    (s t : Bimod R A) (es : ∀ j, act R A s (v j)=w^j.1.val • v j)
    (et : ∀ j, act R A t (v j)=w^j.2.val • v j) :
    ∀ i, ∃ p : Bimod R A, ∀ j, act R A p (v j)=if j=i then v j else 0 := by
  obtain ⟨u,hu⟩ := ht.exists_left_inv
  intro i
  refine ⟨select w u i.1 s * select w u i.2 t, fun j => ?_⟩
  rw [map_mul,mul_apply_eq_comp,selection h hu _ _ _ _ (et j)]
  split_ifs with hj eq eq
  · rw [selection h hu _ _ _ _ (es j),eq,ite_eq_left rfl]
  · rw [selection h hu _ _ _ _ (es j),ite_eq_right (fun hh => eq (Prod.ext hh hj))]
  · exact (hj (congrArg Prod.snd eq)).elim
  · exact map_zero _

theorem azumayaCriterion [Nontrivial R] [FaithfulSMul R A]
    (v : Grid → A) (units : ∀ i, IsUnit (v i))
    (sp : ⊤ ≤ Submodule.span R (Set.range v))
    (pr : ∀ i, ∃ p : Bimod R A, ∀ j, act R A p (v j)=if j=i then v j else 0) :
    IsAzumaya R A ∧ Module.finrank R A=9 := by
  choose p hp using pr
  have li : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have e := congrArg (act R A (p i)) hg
    simp [map_sum,hp] at e
    apply (faithfulSMul_iff_algebraMap_injective R A).mp inferInstance
    rw [map_zero]
    apply (units i).mul_right_cancel
    simpa [Algebra.smul_def] using e
  let b := Module.Basis.mk li sp
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b.mulOpposite
  let := Module.Finite.of_basis b.mulOpposite
  have surj : Function.Surjective (act R A) := by
    intro f
    choose u hu using fun i => (units i).exists_left_inv
    refine ⟨∑ i, ((f (v i)*u i) ⊗ₜ[R] op (1:A)) * p i, b.ext fun j => ?_⟩
    simp [b,map_sum,LinearMap.sum_apply,hp,act, mul_assoc,hu]
  have bij := OrzechProperty.bijective_of_surjective_of_finrank_le
    (act R A).toLinearMap surj (by
      rw [Module.finrank_eq_card_basis (b.tensorProduct b.mulOpposite),
        Module.finrank_eq_card_basis (b.linearMap b)])
  exact ⟨{bij:=bij}, (Module.finrank_eq_card_basis b).trans (by decide)⟩

end Cyclic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
