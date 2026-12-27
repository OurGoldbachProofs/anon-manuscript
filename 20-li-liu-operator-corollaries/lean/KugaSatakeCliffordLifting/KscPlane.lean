import KugaSatakeCliffordLifting.KscClifford

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}

theorem pairVal (a b : V) : (pair Q a b : CliffordAlgebra Q) = ι Q a * ι Q b := rfl

theorem pairSelf (a : V) : pair Q a a = Q a • 1 := by
  rw [pair, EvenHom.contract, Algebra.algebraMap_eq_smul_one]

theorem pairContract (a b c : V) :
    pair Q a b * pair Q b c = Q b • pair Q a c := (even.ι Q).contract_mid _ _ _

theorem pairFlip {a b : V} (h : Q.IsOrtho a b) : pair Q a b = -pair Q b a :=
  Subtype.ext (ι_mul_ι_comm_of_isOrtho h)

theorem pairSquares {a b : V} (h : Q.IsOrtho a b) :
    pair Q a b * pair Q a b = (-(Q a * Q b)) • 1 := by
  conv => lhs; rhs; rw [pairFlip h]
  rw [mul_neg, pairContract, pairSelf, smul_smul, mul_comm, neg_smul]

theorem pairSwap {a b c : V} (hab : Q.IsOrtho a b) (hac : Q.IsOrtho a c)
    (hbc : Q.IsOrtho b c) :
    pair Q a b * pair Q a c = -(pair Q a c * pair Q a b) := by
  rw [pairFlip hab, pairFlip hac, neg_mul_neg, neg_mul_neg]
  conv => lhs; rhs; rw [pairFlip hac.symm]
  conv => rhs; arg 1; rhs; rw [pairFlip hab.symm]
  rw [mul_neg, mul_neg, neg_neg, pairContract, pairContract, pairFlip hbc, smul_neg, neg_neg]

structure Plane (Q : QuadraticForm K V) where
  u : V
  v : V
  unitU : Q u = 1
  unitV : Q v = 1
  perp : Q.IsOrtho u v

variable (p : Plane Q)

def bivector := pair Q p.u p.v

theorem complexSquare : bivector p * bivector p = -1 := by
  rw [bivector, pairSquares p.perp, p.unitU, p.unitV, one_mul, neg_one_smul]

def rotor (c s : K) : even Q := c • (1 : even Q) + s • bivector p

theorem composeRotor (a b c d : K) :
    rotor p a b * rotor p c d = rotor p (a*c-b*d) (a*d+b*c) := by
  simp only [rotor, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    complexSquare]
  module

theorem rotorInverse (c s : K) (h : c^2 + s^2 = 1) :
    rotor p c s * rotor p c (-s) = 1 := by
  rw [composeRotor, show c*c-s*(-s) = 1 by linear_combination h,
    show c*(-s)+s*c = 0 by ring]
  simp [rotor]

theorem bivectorReverse : reverse (bivector p : CliffordAlgebra Q) = -(bivector p).val := by
  rw [bivector, pairVal, reverse.map_mul, reverse_ι, reverse_ι, ι_mul_ι_comm_of_isOrtho p.perp.symm]

theorem rotorReverse (c s : K) :
    star (rotor p c s : CliffordAlgebra Q) = (rotor p c (-s)).val := by
  rw [star_def, involute_eq_of_mem_even (rotor p c s).property]
  simp only [rotor, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one,
    map_add, map_smul, reverse.map_one, bivectorReverse, smul_neg, neg_smul, Subalgebra.coe_neg]

theorem rotorSpin (c s : K) (h : c^2 + s^2 = 1) : (rotor p c s).val ∈ spinGroup Q := by
  have hi := rotorInverse p c s h
  have hj : rotor p c (-s) * rotor p c s = 1 := by
    simpa only [neg_neg] using rotorInverse p c (-s) (by rw [neg_sq,h])
  let g : (CliffordAlgebra Q)ˣ := ⟨_,_, congrArg Subtype.val hi, congrArg Subtype.val hj⟩
  refine spinGroup.mem_iff.mpr ⟨(pinGroup.units_mem_iff (x := g)).mpr ⟨?_, ?_⟩,
    (rotor p c s).property⟩
  · let t : (CliffordAlgebra Q)ˣ :=
      ⟨ι Q p.u, ι Q p.u, by rw [ι_sq_scalar, p.unitU, map_one],
        by rw [ι_sq_scalar, p.unitU, map_one]⟩
    have ht : t ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨p.u, rfl⟩
    have hw : t⁻¹ * g ∈ lipschitzGroup Q := by
      apply Subgroup.subset_closure
      refine ⟨c • p.u + s • p.v, ?_⟩
      change ι Q _ = ι Q p.u * (rotor p c s).val
      simp only [rotor, bivector, pairVal, Subalgebra.coe_add, Subalgebra.coe_smul,
        Subalgebra.coe_one, map_add, map_smul, mul_add, mul_smul_comm, mul_one,
        ← mul_assoc, ι_sq_scalar, p.unitU, map_one, one_mul]
    simpa using (lipschitzGroup Q).mul_mem ht hw
  · change star (rotor p c s).val * (rotor p c s).val = 1 ∧
      (rotor p c s).val * star (rotor p c s).val = 1
    rw [rotorReverse]
    exact ⟨congrArg Subtype.val hj, congrArg Subtype.val hi⟩

def circle (c s : K) (h : c^2 + s^2 = 1) : spinGroup Q := ⟨_, rotorSpin p c s h⟩

theorem projectWeight (x : even Q) (i c s : K) (hi : i*i = -1) :
    rotor p c s * (x - i • (bivector p * x)) = (c+i*s) • (x - i • (bivector p * x)) := by
  simp only [rotor, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    ← mul_assoc, complexSquare, neg_one_mul, add_smul, smul_sub, smul_smul]
  rw [show i*s*i = -s by rw [mul_right_comm, hi, neg_one_mul]]
  module

theorem weightOne (x : even Q) (c s i : K) (hi : i*i = -1) :
    rotor p c s * (x + i • (bivector p * x)) = (c-i*s) • (x + i • (bivector p * x)) := by
  simpa [sub_eq_add_neg] using projectWeight p x (-i) c s (by rw [neg_mul_neg,hi])

end KugaSatakeCliffordLifting
