import CentralSimpleAlgebrasAndCubics.CyclicPeriodSplit
import CentralSimpleAlgebrasAndCubics.PeriodIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

open TensorProduct Window Central
noncomputable section
variable {F : Type} [Field F]

theorem triple_step (A B : CSA.{0,0} F)
    (e : ((A ⊗[F] A) ⊗[F] A) ≃ₐ[F] Matrix (Fin 27) (Fin 27) F) :
    br (tensor (tensor (tensor B A) A) A) = br B :=
  Albert.stabilized ((Algebra.TensorProduct.congr (Algebra.TensorProduct.assoc F F F B A A)
    (AlgEquiv.refl (R:=F) (A₁:=A))).trans <|
    (Algebra.TensorProduct.assoc F F F B (A ⊗[F] A) A).trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=F) (A₁:=B)) e).trans <|
    (matrixEquivTensor (Fin 27) F B).symm)

theorem tensor_base (A B : CSA.{0,0} F) (h : br B = br (ground F)) : br (tensor B A) = br A := by
  have rel : IsBrauerEquivalent B (ground F) := Quotient.exact h
  obtain ⟨n,m,hn,hm,⟨e⟩⟩ := rel
  let eB : (B ⊗[F] Matrix (Fin n) (Fin n) F) ≃ₐ[F] Matrix (Fin m) (Fin m) F :=
    (matrixEquivTensor (Fin n) F B).symm.trans e
  apply Quotient.sound
  exact (show IsBrauerEquivalent (tensor B A) A from
    ⟨n,m,hn,hm,⟨((Algebra.TensorProduct.comm F B A).mapMatrix).trans <|
      (matrixEquivTensor (Fin n) F (A ⊗[F] B)).trans <|
      (Algebra.TensorProduct.assoc F F F A B _).trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=F) (A₁:=A)) eB).trans <|
      (matrixEquivTensor (Fin m) F A).symm⟩⟩)

theorem period_three (A : CSA.{0,0} F)
    (e : ((A ⊗[F] A) ⊗[F] A) ≃ₐ[F] Matrix (Fin 27) (Fin 27) F)
    (hn : br A ≠ br (ground F)) : HasPeriod A 3 := by
  refine ⟨by decide,fun r => ?_⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [twists]
    | 1 =>
      have he : br (twists (ground F) A 1) = br A :=
        Albert.stabilized ((Algebra.TensorProduct.lid F A).trans (matrixOne F A).symm)
      rw [he]
      exact iff_of_false hn (by decide)
    | 2 =>
      refine iff_of_false ?_ (by decide)
      intro hs
      have he := tensor_base A (twists (ground F) A 2) hs
      exact hn (he.symm.trans (triple_step A (ground F) e))
    | n+3 =>
      rw [twists,twists,twists,triple_step A _ e,← Nat.dvd_add_iff_left (dvd_refl 3)]
      exact ih n (by omega)

variable {a b ω : F}

def symbolCSA (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) : CSA.{0,0} F :=
  let _ := simple ha hb hw
  let _ := central ha hb hw
  let _ := Module.Finite.of_basis (basis ha hb hw)
  pack F (Symbol a b ω)

theorem symbol_period (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3)
    (h : br (symbolCSA ha hb hw) ≠ br (ground F)) : HasPeriod (symbolCSA ha hb hw) 3 :=
  period_three (symbolCSA ha hb hw) (cubeSplit ha hb hw) h

theorem domain_of_nonsplit (A : CSA.{0,0} F) (hd : Module.finrank F A = 9)
    (hs : ¬ Nonempty (A ≃ₐ[F] Mat F)) : NoZeroDivisors A := by
  have := IsArtinianRing.of_finite F A
  obtain ⟨n,hn,D,dr,alg,fd,⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  have he : 9 = n * n * Module.finrank F D := by
    simpa [Module.finrank_matrix,hd] using e.toLinearEquiv.finrank_eq
  have hle : n*n ≤ 9 := Nat.le_of_dvd (by decide) ⟨_,he⟩
  have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn.out
  have h3 : n ≤ 3 := by nlinarith
  interval_cases n
  · let f := e.trans (matrixOne F D)
    constructor
    intro u v huv
    have h : f u * f v = 0 := by rw [← map_mul,huv,map_zero]
    simpa only [map_eq_zero_iff f f.injective] using mul_eq_zero.mp h
  · omega
  · have hd' : Module.finrank F F = Module.finrank F D := by rw [Module.finrank_self]; omega
    let g := Algebra.ofId F D
    have hi : Function.Injective g := (algebraMap F D).injective
    let d := AlgEquiv.ofBijective g ⟨hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd' (f:=g.toLinearMap)).mp hi⟩
    exact (hs ⟨e.trans d.symm.mapMatrix⟩).elim

theorem period_index_three (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3)
    (h : ¬ Nonempty (Symbol a b ω ≃ₐ[F] Mat F)) :
    HasPeriod (symbolCSA ha hb hw) 3 ∧ HasIndex (br (symbolCSA ha hb hw)) 3 := by
  let A := symbolCSA ha hb hw
  have hd : Module.finrank F A = 9 := dimension ha hb hw
  have := domain_of_nonsplit A hd h
  have := NoZeroDivisors.to_isDomain A
  refine ⟨symbol_period ha hb hw ?_, A,rfl,fun _ hz => FiniteDimensional.isUnit F hz,hd⟩
  intro hc
  have he := divisionClassRank F A hc
  rw [hd] at he
  contradiction

end

end Cyclic
end CentralSimpleAlgebrasAndCubics

