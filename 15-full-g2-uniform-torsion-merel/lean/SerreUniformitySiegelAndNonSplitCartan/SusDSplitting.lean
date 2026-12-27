import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix


theorem quadratic_root (p : Nat.Primes) (a b : ZMod p.val) :
    ∃ r : GaloisField p.val 2, r^2 = algebraMap (ZMod p.val) _ a +
      algebraMap (ZMod p.val) _ b * r := by
  by_cases h : ∃ t : ZMod p.val, t ^ 2 = a + b*t
  · obtain ⟨t,ht⟩ := h
    exact ⟨algebraMap (ZMod p.val) _ t,by rw [← map_pow,ht,map_add,map_mul]⟩
  have : Fact (∀ t, t^2 ≠ a + b*t) := ⟨fun t ht => h ⟨t,ht⟩⟩
  have hc : Nat.card (QuadraticAlgebra (ZMod p.val) a b) = p.val ^ 2 := by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _),Nat.card_prod,
      Nat.card_eq_fintype_card,ZMod.card,sq]
  let e := GaloisField.algEquivGaloisField _ _ hc
  let w : QuadraticAlgebra (ZMod p.val) a b := ⟨0,1⟩
  refine ⟨e w,?_⟩
  rw [← map_pow, ← e.commutes, ← e.commutes, ← map_mul,← map_add]
  apply congrArg e
  ext <;> simp [w,sq]

noncomputable def toQuadratic (p : Nat.Primes) :
    ResidualGroup p →* GL (Fin 2) (GaloisField p.val 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p.val) _)

theorem quadratic_injective (p : Nat.Primes) :
    Function.Injective (toQuadratic p) := by
  intro g h he
  apply Units.ext
  ext i j
  exact (algebraMap (ZMod p.val) (GaloisField p.val 2)).injective
    (congrArg (fun x : GL (Fin 2) (GaloisField p.val 2) => x.val i j) he)

theorem quadratic_eigenvalue {p : Nat.Primes} (g : ResidualGroup p) :
    ∃ r, r ^ 2 = -(toQuadratic p g).val.det + (toQuadratic p g).val.trace * r := by
  obtain ⟨r,hr⟩ := quadratic_root p (-g.val.det) g.val.trace
  refine ⟨r,?_⟩
  simpa [toQuadratic,GeneralLinearGroup.map_apply,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two] using hr

end SerreUniformitySiegelAndNonSplitCartan
