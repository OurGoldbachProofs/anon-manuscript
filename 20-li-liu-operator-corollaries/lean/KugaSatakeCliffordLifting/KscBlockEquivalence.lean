import KugaSatakeCliffordLifting.KscOctAlgebra
import KugaSatakeCliffordLifting.KscHalfSpin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K : Type*} [Field K] {d : K}

abbrev Blocks (K : Type*) [Field K] := (Module.End K (Oct K)) × (Module.End K (Oct K))

def onBlocks (d : K) : even (octForm d) →ₗ[K] Blocks K where
  toFun a := (plusAct a.val, minusAct a.val)
  map_add' x y := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
      simp [plusAct,minusAct]
  map_smul' r x := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
      simp [plusAct,minusAct]

theorem twoHalves (a : even (octForm d)) (x y : Oct K) :
    cliffAction d a.val (x,y) = ((onBlocks d a).1 x, (onBlocks d a).2 y) :=
  actionBlocks _ a.property _ _

def blockHom (d : K) : even (octForm d) →ₐ[K] Blocks K :=
  AlgHom.mk' {
    toFun := onBlocks d
    map_zero' := map_zero _
    map_add' := map_add _
    map_one' := by
      apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp [onBlocks,plusAct,minusAct]
    map_mul' := by
      intro a b
      apply Prod.ext <;> apply LinearMap.ext <;> intro z
      · have e := (show cliffAction d (a*b).val (z,0) =
          ((onBlocks d a).1 ((onBlocks d b).1 z), (onBlocks d a).2 ((onBlocks d b).2 0)) by
            rw [Subalgebra.coe_mul,map_mul,mul_apply_eq_comp,twoHalves,twoHalves])
        have he := congrArg Prod.fst e
        exact he
      · have e := (show cliffAction d (a*b).val (0,z) =
          ((onBlocks d a).1 ((onBlocks d b).1 0), (onBlocks d a).2 ((onBlocks d b).2 z)) by
            rw [Subalgebra.coe_mul,map_mul,mul_apply_eq_comp,twoHalves,twoHalves])
        have he := congrArg Prod.snd e
        exact he }
    (map_smul (onBlocks d))

variable [CharZero K]

theorem evenBlocksBijective (hd : d ≠ 0) : Function.Bijective (blockHom d) := by
  have hi : Function.Injective (blockHom d) := by
    intro a b h
    change onBlocks d a = onBlocks d b at h
    apply Subtype.ext
    apply (gammaBijective hd).1
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [twoHalves,twoHalves,h]
  obtain ⟨E⟩ := diagonalOct hd
  let := eightAz E
  let := Module.Finite.of_injective (even (octForm d)).toSubmodule.subtype
    (even (octForm d)).toSubmodule.subtype_injective
  have eq : Module.finrank K (even (octForm d)) = Module.finrank K (Blocks K) := by
    rw [evenDimension E.b _ (E.regular 0),Module.finrank_prod,Module.finrank_linearMap K K,
      dimensionOct]
    rfl
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
    (f := (blockHom d).toLinearMap)).mp hi⟩

def halfSpinIsomorphism (hd : d ≠ 0) : even (octForm d) ≃ₐ[K] Blocks K :=
  AlgEquiv.ofBijective (blockHom d) (evenBlocksBijective hd)

theorem spinFaithful (hd : d ≠ 0) (g h : spinGroup (octForm d))
    (e : spinTriple g = spinTriple h) : g = h := by
  have hp : plusAct g.val = plusAct h.val := congrArg (fun t : related d => t.val.2.1.toLinearMap) e
  have hm : minusAct g.val = minusAct h.val := congrArg (fun t : related d => t.val.2.2.toLinearMap) e
  have eq : blockHom d (spinEven g) = blockHom d (spinEven h) := Prod.ext hp hm
  exact Subtype.ext (congrArg (fun a : even (octForm d) => a.val) ((evenBlocksBijective hd).1 eq))

end KugaSatakeCliffordLifting
