module
public import EffectiveModularCurvesAndIsogenies.EllipticSheetCount
public import EffectiveModularCurvesAndIsogenies.ShimuraArithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

noncomputable def cycleCount {X : Type*} [Finite X] (σ : Equiv.Perm X) : ℕ := by
  classical
  letI := Fintype.ofFinite X
  exact σ.cycleType.card + Nat.card (Function.fixedPoints σ)

theorem prime_cycles {X : Type*} [Finite X] (σ : Equiv.Perm X) {p : ℕ} (hp : p.Prime)
    (h : σ^p = 1) :
    cycleCount σ * p = Nat.card X + (p-1) * Nat.card (Function.fixedPoints σ) := by
  classical
  let := Fintype.ofFinite X
  have hre : σ.cycleType = Multiset.replicate σ.cycleType.card p := by
    apply Multiset.eq_replicate_card.mpr
    intro a ha
    have := Equiv.Perm.two_le_of_mem_cycleType ha
    exact (hp.eq_one_or_self_of_dvd a
      (dvd_trans (Equiv.Perm.dvd_of_mem_cycleType ha) (orderOf_dvd_of_pow_eq_one h))).resolve_left
      (by omega)
  have hsum := congrArg Multiset.sum hre
  rw [Multiset.sum_replicate, smul_eq_mul] at hsum
  have hle : σ.cycleType.sum ≤ Fintype.card X := by
    rw [Equiv.Perm.sum_cycleType]
    exact Finset.card_le_univ _
  unfold cycleCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, σ.card_fixedPoints,
    add_mul, ← hsum, Nat.sub_mul p 1, one_mul, mul_comm p]
  have hp' := Nat.le_mul_of_pos_right (Fintype.card X - σ.cycleType.sum) hp.pos
  omega

theorem minus_identity_trivial (n : ℕ) : (MulAction.toPerm (-1 : SL(2, ℤ)) :
    Equiv.Perm (Sheets n)) = 1 := by
  ext x
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk ((-1 : SL(2, ℤ)) * A) : Sheets n) = QuotientGroup.mk A
  rw [sheet_eq, coe_mul, coe_neg, coe_one, Matrix.neg_mul, Matrix.one_mul]
  simp [mul_comm]

theorem rotation_powers : S^2 = (-1 : SL(2, ℤ)) ∧ (S*T)^3 = (-1 : SL(2, ℤ)) := by
  constructor <;> apply Matrix.SpecialLinearGroup.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem cycle_counts (n : ℕ) [NeZero n] :
    cycleCount (MulAction.toPerm S : Equiv.Perm (Sheets n)) = (psi n + nuTwo n)/2 ∧
    cycleCount (MulAction.toPerm (S*T) : Equiv.Perm (Sheets n)) = (psi n + 2*nuThree n)/3 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let ρ := MulAction.toPermHom SL(2, ℤ) (Sheets n)
  have h₂ : (ρ S)^2 = 1 := by rw [← map_pow, rotation_powers.1]; exact minus_identity_trivial n
  have h₃ : (ρ (S*T))^3 = 1 := by rw [← map_pow, rotation_powers.2]; exact minus_identity_trivial n
  have u := (rotation_fixes n hn 0).trans (fixed_lines n hn).1
  have v := (rotation_fixes n hn 1).trans (fixed_lines n hn).2
  unfold rotationFixed at u v
  rw [first_rotations.1] at u
  rw [first_rotations.2] at v
  change Nat.card (Function.fixedPoints (ρ S)) = nuTwo n at u
  change Nat.card (Function.fixedPoints (ρ (S*T))) = nuThree n at v
  have m : Nat.card (Sheets n) = psi n := (Subgroup.index_eq_card _).symm.trans
    (congruence_index n hn)
  have a := prime_cycles _ Nat.prime_two h₂
  have b := prime_cycles _ Nat.prime_three h₃
  change cycleCount (ρ S) = _ ∧ cycleCount (ρ (S*T)) = _
  rw [u,m] at a
  rw [v,m] at b
  omega

/-- Euler genus of the modular dessin. The edges are the actual cosets.
    The black and white vertices are the cycles of the two rotations.
    The faces are the translation orbits. -/
noncomputable def dessinGenus (n : ℕ) [NeZero n] :=
  (2 + Nat.card (Sheets n) - cycleCount (MulAction.toPerm S : Equiv.Perm (Sheets n))
    - cycleCount (MulAction.toPerm (S*T) : Equiv.Perm (Sheets n))
    - Nat.card (ParabolicOrbits n)) / 2

theorem dessin_euler (n : ℕ) [NeZero n] :
    2*genus n + cycleCount (MulAction.toPerm S : Equiv.Perm (Sheets n)) +
      cycleCount (MulAction.toPerm (S*T) : Equiv.Perm (Sheets n)) +
      Nat.card (ParabolicOrbits n) = 2 + Nat.card (Sheets n) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have m : Nat.card (Sheets n) = psi n := (Subgroup.index_eq_card _).symm.trans
    (congruence_index n hn)
  rw [(cycle_counts n).1, (cycle_counts n).2, all_cusp_orbits n hn, m]
  exact euler_characteristic n hn

theorem dessin_genus_eq (n : ℕ) [NeZero n] : dessinGenus n = genus n := by
  have := dessin_euler n
  unfold dessinGenus
  omega

theorem dessin_shimura (n : ℕ) [NeZero n] :
    (dessinGenus n : ℚ) = 1 + (Gamma0 n).index / (12:ℚ)
      - (nuTwo n : ℚ)/4 - (nuThree n : ℚ)/3 - (cusp n : ℚ)/2 := by
  rw [dessin_genus_eq]
  exact shimura_formula n (Nat.pos_of_ne_zero (NeZero.ne n))

#print axioms prime_cycles
#print axioms minus_identity_trivial
#print axioms rotation_powers
#print axioms cycle_counts
#print axioms dessin_euler
#print axioms dessin_genus_eq
#print axioms dessin_shimura
end EffectiveModularCurvesAndIsogenies
