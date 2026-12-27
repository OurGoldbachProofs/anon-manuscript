module

public import EffectiveMordellLangAndChabauty.ShiftIntersections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Finset Polynomial
variable {ι : Type}

theorem naturalOrder {x : ℂˣ} {a : ℤ} (e : x^a = 1) : x^a.natAbs = 1 := by
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h|h
  · exact (zpow_natCast x _).symm.trans ((congrArg (x ^ ·) h.symm).trans e)
  · have h' := congrArg (fun j : ℤ => x^j) h
    rw [zpow_neg, zpow_natCast, e] at h'
    exact inv_eq_one.mp h'.symm

theorem determinantOrder {X Y : ℂˣ} {a b c d : ℤ}
    (h : character X Y a b = 1) (k : character X Y c d = 1) :
    X^(a*d-b*c).natAbs = 1 ∧ Y^(a*d-b*c).natAbs = 1 := by
  have sub (i j : ℤ) :
      X^(a*i-c*j) * Y^(b*i-d*j) = 1 := by
    simp only [zpow_sub, zpow_mul, ← div_eq_mul_inv]
    rw [div_mul_div_comm, ← mul_zpow, ← mul_zpow]
    change character X Y a b ^ i / character X Y c d ^ j = 1
    rw [h,k,one_zpow,one_zpow,div_one]
  constructor
  · apply naturalOrder
    simpa only [mul_comm c b, mul_comm d b, sub_self, zpow_zero, mul_one] using sub d b
  · apply naturalOrder
    simpa only [show a * (-c) - c * (-a) = 0 by ring,
      show b * (-c) - d * (-a) = a*d-b*c by ring, zpow_zero, one_mul] using sub (-c) (-a)

/-- A finite set of simultaneous exponents obtained from the support alone. -/
def TorusEquation.exponents (F : TorusEquation ι) : Finset ℕ :=
  let t := (F.terms ×ˢ F.terms).image fun q =>
    (F.first q.1 - F.first q.2, F.second q.1 - F.second q.2)
  ((t ×ˢ t).image fun q =>
    F.terms.card.factorial * (q.1.1 * q.2.2 - q.1.2 * q.2.1).natAbs).erase 0

def TorusEquation.torsionPoints (F : TorusEquation ι) : Set (ℂˣ × ℂˣ) :=
  {P | F.atPoint P.1 P.2 = 0 ∧ ∃ n : ℕ, n ≠ 0 ∧ P.1^n = 1 ∧ P.2^n = 1}

theorem supportBound (F : TorusEquation ι) (hn : F.noTorsionCoset)
    {P : ℂˣ × ℂˣ} (hp : P ∈ F.torsionPoints) :
    ∃ n ∈ F.exponents, P.1^n = 1 ∧ P.2^n = 1 := by
  obtain ⟨e,N,hN,hx,hy⟩ := hp
  obtain ⟨i,hi,j,hj,k,hk,l,hl,u,v,h⟩ := twoDirections F hn hN hx hy e
  obtain ⟨p,q⟩ := determinantOrder u v
  rw [← pow_mul] at p q
  refine ⟨_, mem_erase.mpr ⟨mul_ne_zero (Nat.factorial_ne_zero _)
    (Int.natAbs_ne_zero.mpr h), ?_⟩, p, q⟩
  exact mem_image.mpr ⟨((F.first i - F.first j, F.second i - F.second j),
    (F.first k - F.first l, F.second k - F.second l)), mem_product.mpr ⟨mem_image.mpr
    ⟨(i,j), mem_product.mpr ⟨hi,hj⟩,rfl⟩, mem_image.mpr
    ⟨(k,l),mem_product.mpr ⟨hk,hl⟩,rfl⟩⟩, rfl⟩

/-- Effective finiteness for every rational Laurent equation, including
repeated factors and reducible curves. -/
theorem effectiveTorusCount (F : TorusEquation ι) (hn : F.noTorsionCoset) :
    F.torsionPoints.Finite ∧ F.torsionPoints.ncard ≤ ∑ n ∈ F.exponents, n^2 := by
  classical
  let f (n : ℕ) : ℂ[X] := X^n - C 1
  let R (n : ℕ) := (f n).roots.toFinset
  let S := F.exponents.biUnion fun n => R n ×ˢ R n
  let ρ : (ℂˣ × ℂˣ) → (ℂ × ℂ) := fun P => (P.1.val,P.2.val)
  have inj : Function.Injective ρ :=
    fun _ _ e => Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e))
  have deg (n : ℕ) : (f n).natDegree = n := natDegree_X_pow_sub_C _
  have sub : ρ '' F.torsionPoints ⊆ (S : Set (ℂ × ℂ)) := by
    rintro _ ⟨P,hp,rfl⟩
    obtain ⟨n,hn',p,q⟩ := supportBound F hn hp
    have ne : f n ≠ 0 := fun hh => (mem_erase.mp hn').1 (by rw [← deg n, hh, natDegree_zero])
    have aux (z : ℂˣ) (h : z^n = 1) : z.val ∈ R n := by
      unfold R
      rw [Multiset.mem_toFinset, mem_roots ne]
      simp [IsRoot, f, ← Units.val_pow_eq_pow_val, h]
    exact mem_biUnion.mpr ⟨n,hn',mem_product.mpr ⟨aux P.1 p, aux P.2 q⟩⟩
  have fin := (S.finite_toSet.subset sub).of_finite_image inj.injOn
  refine ⟨fin,?_⟩
  rw [← Set.ncard_image_of_injective _ inj]
  apply (Set.ncard_le_ncard sub).trans
  rw [Set.ncard_coe_finset]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro n _
  have b : (R n).card ≤ n :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg n).le)
  rw [card_product, sq]
  exact Nat.mul_le_mul b b

#print axioms naturalOrder
#print axioms determinantOrder
#print axioms supportBound
#print axioms effectiveTorusCount

end EffectiveMordellLangAndChabauty
