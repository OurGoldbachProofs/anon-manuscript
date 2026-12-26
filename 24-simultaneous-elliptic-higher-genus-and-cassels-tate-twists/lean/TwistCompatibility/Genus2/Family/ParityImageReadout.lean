import TwistCompatibility.Genus2.Family.ParityCoordinates

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison

local notation "𝔹" => ZMod 2

/-- Extraction of one branch coordinate, with zero padding at short places. -/
def branchDigit (w : Place) (a : Fin 4) (k : Fin 3) : Local w →ₗ[𝔹] 𝔹 :=
  if h : 4*k.val + a.val < 2*w.h then LinearMap.proj ⟨_,h⟩ else 0

theorem branchDigit_apply (w : Place) (a : Fin 4) (k : Fin 3) (x : Local w) :
    branchDigit w a k x = readout w x a k := by
  unfold branchDigit readout
  split <;> rfl

theorem shifted_digit (w : Place) (a : Fin 4) (k : Fin 3)
    {n j : ℕ} (hn : n < 16) (hj : j < w.h/2) :
    branchDigit w a k (bits (2*w.h) (n <<< (4*j))) =
      if k.val = j then bits 4 n a else 0 := by
  rw [branchDigit_apply,readout]
  by_cases he : k.val = j
  · subst j
    rw [dite_eq_left (by omega),ite_eq_left rfl]
    simp [bits,Nat.testBit_shiftLeft]
  · rw [ite_eq_right he]
    split
    · simp only [bits,Nat.testBit_shiftLeft]
      rcases lt_or_gt_of_ne he with h|h
      · simp [show ¬4*k.val + a.val ≥ 4*j by omega]
      · have hb : n < 2^(4*k.val + a.val - 4*j) :=
          lt_of_lt_of_le hn (show 2^4 ≤ 2^(4*k.val + a.val - 4*j) from
            Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hb]
    · rfl

theorem column_width (d : ℤ) (p j : ℕ) : columnCode p j < 2^((signature d p).h/2) := by
  by_cases hp : p = 0
  · subst p
    simp only [columnCode,signature,↓reduceIte,Place.h]
    exact Fin.isLt _
  by_cases hq : p = 2
  · subst p
    simp only [columnCode,signature,↓reduceIte,Place.h,show (2 : ℕ) ≠ 0 by decide]
    split
    · decide
    · exact lt_trans (Fin.isLt _) (by decide)
  have hh : (signature d p).h = 4 := by
    simp only [signature,hp,hq,↓reduceIte]
    split_ifs <;> rfl
  rw [hh]
  simp only [columnCode,hp,hq,↓reduceIte]
  split
  · decide
  · exact lt_trans (Fin.isLt _) (by decide)

theorem projected_localization (d : ℤ) (S : Finset ℕ) (p : ℕ) (x : Restricted ↥S)
    (a : Fin 4) (k : Fin 3) {u v : ℕ} (hu : u < 16) (hv : v < 16) :
    branchDigit (signature d p) a k
      (localize (signature d p) (fun j : ↥S => digit p j.val) u v x) =
    ∑ j : ↥S, digit p j.val k.val *
      (x j 0 * bits 4 u a + x j 1 * bits 4 v a) := by
  let w := signature d p
  change branchDigit w a k (∑ j : ↥S, ∑ i : Fin (w.h/2), digit p j.val i.val •
    (x j 0 • bits (2*w.h) (u <<< (4*i.val)) + x j 1 • bits (2*w.h) (v <<< (4*i.val)))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  simp only [map_smul,map_add,smul_eq_mul]
  by_cases hk : k.val < w.h/2
  · rw [Finset.sum_eq_single (⟨k.val,hk⟩ : Fin (w.h/2))]
    · rw [shifted_digit w a k hu hk,shifted_digit w a k hv hk,ite_eq_left rfl,ite_eq_left rfl]
    · intro i _ hi
      have h : k.val ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [shifted_digit w a k hu i.isLt,shifted_digit w a k hv i.isLt,h]
    · simp
  · have hz : digit p j.val k.val = 0 := by
      have hb := lt_of_lt_of_le (column_width d p j.val)
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
      simp [digit,Nat.testBit_lt_two_pow hb]
    rw [hz,zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : k.val ≠ i.val := by omega
    simp [shifted_digit w a k hu i.isLt,shifted_digit w a k hv i.isLt,h]

theorem readout_image (d : ℤ) (S : Finset ℕ) (x : Restricted ↥S × Restricted ↥S)
    (p : ↥S) (a : Fin 4) :
    readout (signature d p.val) (imageMap d S x p) a =
      ∑ j : ↥S, sourceBasis (x.1 j,x.2 j) a • column p.val j.val := by
  funext k
  rw [← branchDigit_apply,imageMap,LinearMap.pi_apply,LinearMap.coprod_apply,map_add,
    projected_localization d S _ _ _ _ (by decide) (by decide),
    projected_localization d S _ _ _ _ (by decide) (by decide),
    ← Finset.sum_add_distrib,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [generators_basis]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,column]
  rw [← mul_add,mul_comm]

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
