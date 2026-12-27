import SerreUniformitySiegelAndNonSplitCartan.SusDLines
import SerreUniformitySiegelAndNonSplitCartan.SusDCentralizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
variable {p : Nat.Primes} {J : Subgroup (ResidualGroup p)}

/-- A nontriangular commuting family generates at most a quadratic algebra. -/
theorem abelian_alternative
    (hj : ∀ g ∈ J, ∀ h ∈ J, g * h = h * g) : StableLine p J ∨ QuadraticImage p J := by
  by_cases h : J ≤ Cartan.borel (ZMod p.val)
  · exact Or.inl (line_of_upper h)
  obtain ⟨g,hg,hn⟩ := Set.not_subset.mp h
  have hz : g.val 1 0 ≠ 0 := hn
  have hs : ∀ y ∈ J, ∃ a b : ZMod p.val,
      y.val = a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p.val)) + b • g.val :=
    fun y hy => commute_span g.val y.val hz (congrArg Units.val (hj _ hg _ hy))
  by_cases hr : ∃ r, r ^ 2 = - g.val.det + g.val.trace * r
  · left
    obtain ⟨r,he⟩ := hr
    refine ⟨![r - g.val 1 1,g.val 1 0], fun e => hz (congrFun e 1), ?_⟩
    intro y hy
    obtain ⟨a,b,hb⟩ := hs y hy
    refine ⟨a + b*r, ?_⟩
    rw [hb,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
      explicit_eigenvector _ _ he,add_smul,mul_smul]
  · right
    have : Fact (∀ r, r ^ 2 ≠ - g.val.det + g.val.trace * r) :=
      ⟨fun r he => hr ⟨r,he⟩⟩
    let A := QuadraticAlgebra (ZMod p.val) (-g.val.det) g.val.trace
    have hc : Nat.card A = p.val ^ 2 := by
      rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _),Nat.card_prod,
        Nat.card_eq_fintype_card,ZMod.card,sq]
    let e : A ≃ₐ[ZMod p.val] GaloisField p.val 2 := GaloisField.algEquivGaloisField _ _ hc
    let f : A →ₐ[ZMod p.val] Matrix (Fin 2) (Fin 2) (ZMod p.val) :=
      QuadraticAlgebra.lift ⟨g.val,two_square _⟩
    refine ⟨f.comp e.symm.toAlgHom,?_⟩
    intro y hy
    obtain ⟨a,b,hb⟩ := hs y hy
    refine ⟨e ⟨a,b⟩,?_⟩
    change f (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact hb.symm

end SerreUniformitySiegelAndNonSplitCartan
