import CondensedFrontier.Uniform
import CondensedDeepExt.CrtPrime
import CondensedDeepExt.CrtResidues

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier.Scale

local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {T : LightProfinite.{0}}
open Crt

lemma scale_residues (f : Fr T ⟶ Adic p) (n r : ℕ) (t : T) :
    residues (w := fixedBase p) (r • f) n t = r • residues f n t := by
  rw [residues,Preadditive.nsmul_comp,map_nsmul (readLC T (A := ZMod _)),
    LocallyConstant.smul_apply]
  rfl

lemma multiple_tail (f : Fr T ⟶ Adic p) {n r : ℕ} (hn : n ≤ r) (t : T) :
    residues (w := fixedBase p) (p ^ r • f) n t = 0 := by
  rw [scale_residues,nsmul_eq_mul]
  have h : place (fixedBase p) n ∣ p ^ r :=
    (place_mono _ hn).trans (dvd_of_eq (place_power p r))
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]

lemma divide_section (hp : 2 ≤ p) (f : Fr T ⟶ Adic p) (r : ℕ)
    (h : ∀ t, residues (w := fixedBase p) f r t = 0) :
    ∃ g : Fr T ⟶ Adic p, p ^ r • g = f := by
  let w := fixedBase p
  have hw : ∀ i, 2 ≤ w i := fun _ => hp
  let x := residues (w := w) f
  let d := (p : ℤ) ^ r
  let y (n : ℕ) := (representatives x (r+n)).map (fun a => a / d)
  have he (n : ℕ) (t : T) : d * y n t = representatives x (r+n) t := by
    apply Int.mul_ediv_cancel_of_dvd
    have en : (representatives x (r+n) t : ZMod (place w r)) = 0 := by
      have e := red_residue (w := w) f (Nat.le_add_right r n) t
      rw [h] at e
      rw [← map_intCast (red (place_mono w (Nat.le_add_right r n))),rep_cast hw]
      exact e
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp en
    rw [show place w r = p^r from place_power _ _,Nat.cast_pow] at hd
    exact hd
  let a : Family w T := fun n => (y n).map (fun b : ℤ => (b : ZMod (place w n)))
  have ha : Compatible a := by
    intro i t
    change transition w i (y (i+1) t : ZMod _) = (y i t : ZMod _)
    rw [map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hd := rep_dvd hw (residues_compatible (w := w) f) (r+i) t
    have hl : (place w (r+i) : ℤ) = d * (place w i : ℤ) := by
      rw [show place w (r+i) = p^(r+i) from place_power _ _,
        show place w i = p^i from place_power _ _,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    have hm : d ≠ 0 := pow_ne_zero _ (by omega : (p : ℤ) ≠ 0)
    apply (mul_dvd_mul_iff_left hm).mp
    rw [← hl,mul_sub,he,he]
    exact dvd_neg.mp (by rw [neg_sub]; exact hd)
  obtain ⟨g,hg⟩ := residues_surjective hw ha
  refine ⟨g,section_ext hw ?_⟩
  intro i t
  rw [scale_residues,hg,nsmul_eq_mul]
  change ((p^r : ℕ) : ZMod (place w i)) * (y i t : ZMod _) = _
  have e := red_residue (w := w) f (Nat.le_add_left i r) t
  rw [← rep_cast hw x (r+i) t,← he,map_intCast,Int.cast_mul] at e
  simpa only [d,Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using e

end CondensedFrontier.Scale
