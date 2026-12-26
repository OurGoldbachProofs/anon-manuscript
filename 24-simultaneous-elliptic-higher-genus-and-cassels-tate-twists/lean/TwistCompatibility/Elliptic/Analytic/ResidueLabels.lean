import Mathlib

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

def OddSupport (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2

def modulus (S : Finset ℕ) : ℕ := 8 * ∏ p ∈ S, p

abbrev Label (S : Finset ℕ) := (ZMod 8)ˣ × (↥S → ℤˣ)

theorem label_card (S : Finset ℕ) : Fintype.card (Label S) = 4 * 2 ^ S.card := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    show Fintype.card (ZMod 8)ˣ = 4 by decide +kernel,
    show Fintype.card ℤˣ = 2 by decide +kernel]

variable {S : Finset ℕ}

theorem label_square (a : Label S) : a ^ 2 = 1 := by
  apply Prod.ext
  · exact (by decide +kernel : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1) a.1
  exact funext fun p => Int.units_sq (a.2 p)

theorem support_positive (hs : OddSupport S) : 0 < ∏ p ∈ S, p :=
  prod_pos fun p hp => (hs p hp).1.pos

theorem eight_dvd (S : Finset ℕ) : 8 ∣ modulus S := dvd_mul_right _ _

theorem factor_dvd (p : ↥S) : p.val ∣ modulus S :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem id p.property) _

def legendreAt (hs : OddSupport S) (p : ↥S) (q : ℕ) : ℤ :=
  letI : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
  legendreSym p.val q

def legendreUnit (hs : OddSupport S) (p : ↥S) : (ZMod p.val)ˣ →* ℤˣ :=
  letI : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
  (quadraticChar (ZMod p.val)).toUnitHom

def readLabel (hs : OddSupport S) : (ZMod (modulus S))ˣ →* Label S :=
  (ZMod.unitsMap (eight_dvd S)).prod
    (MonoidHom.pi fun p => (legendreUnit hs p).comp (ZMod.unitsMap (factor_dvd p)))

def matchesClass (hs : OddSupport S) (a : Label S) (q : ℕ) : Prop :=
  ∃ u : (ZMod (modulus S))ˣ, (u : ZMod (modulus S)) = q ∧ readLabel hs u = a

theorem sign_onto (hs : OddSupport S) (p : ↥S) :
    Function.Surjective (legendreUnit hs p) := by
  let : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
  intro s
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨1, map_one _⟩
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod p.val)
    (by rw [ZMod.ringChar_zmod_n]; exact (hs _ p.property).2)
  exact ⟨a, Units.ext ha⟩

theorem is_unit_of_coordinates {q : ℕ} (h : IsUnit (q : ZMod 8))
    (ho : ∀ p : ↥S, IsUnit (q : ZMod p.val)) : Nat.Coprime q (modulus S) := by
  rw [modulus, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
  exact ⟨(ZMod.isUnit_iff_coprime _ _).mp h,
    fun p hp => (ZMod.isUnit_iff_coprime _ _).mp (ho ⟨p, hp⟩)⟩

theorem matchesClass_iff (hs : OddSupport S) (a : Label S) (q : ℕ) :
    matchesClass hs a q ↔ (q : ZMod 8) = ↑a.1 ∧
      ∀ p : ↥S, legendreAt hs p q = ↑(a.2 p) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    constructor
    · change (q : ZMod 8) = ↑(ZMod.unitsMap (eight_dvd S) u)
      rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast (eight_dvd S)]
    intro p
    let : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
    change legendreSym p.val q = (quadraticChar (ZMod p.val)) ↑(ZMod.unitsMap (factor_dvd p) u)
    rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast (factor_dvd p), legendreSym, Int.cast_natCast]
  rintro ⟨he, ho⟩
  have hu : Nat.Coprime q (modulus S) := by
    refine is_unit_of_coordinates (S := S) (he.symm ▸ a.1.isUnit) ?_
    intro p
    let : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
    rw [isUnit_iff_ne_zero]
    intro hz
    have hq := ho p
    unfold legendreAt legendreSym at hq
    rw [Int.cast_natCast, hz, MulChar.map_zero] at hq
    exact (a.2 p).ne_zero hq.symm
  refine ⟨ZMod.unitOfCoprime _ hu, rfl, Prod.ext (Units.ext ?_) (funext fun p => Units.ext ?_)⟩
  · change ↑(ZMod.unitsMap (eight_dvd S) (ZMod.unitOfCoprime _ hu)) = (a.1 : ZMod 8)
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (eight_dvd S), he]
  let : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
  change quadraticChar (ZMod p.val) ↑(ZMod.unitsMap (factor_dvd p) (ZMod.unitOfCoprime _ hu)) =
    ↑(a.2 p)
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (factor_dvd p), ← ho]
  unfold legendreAt legendreSym
  rw [Int.cast_natCast]

/-- Chinese remaindering on the actual modulo-eight and odd residue coordinates. -/
theorem label_onto (hs : OddSupport S) : Function.Surjective (readLabel hs) := by
  intro a
  choose z hz using fun p : ↥S => sign_onto hs p (a.2 p)
  let m : Option ↥S → ℕ := fun i => i.elim 8 Subtype.val
  let y : Option ↥S → ℕ := fun i =>
    i.elim (a.1 : ZMod 8).val (fun p => (z p : ZMod p.val).val)
  have hpos : ∀ i ∈ univ, m i ≠ 0 := by
    rintro (_ | p) _
    · exact (by decide : (8 : ℕ) ≠ 0)
    exact (hs _ p.property).1.ne_zero
  have hcop (p : ↥S) : Nat.Coprime p.val 8 :=
    ((Nat.coprime_primes (hs _ p.property).1 Nat.prime_two).mpr (hs _ p.property).2).pow_right 3
  have pp : (↑(univ : Finset (Option ↥S)) : Set (Option ↥S)).Pairwise
      (Function.onFun Nat.Coprime m) := by
    rintro (_ | p) _ (_ | q) _ h
    · exact False.elim (h rfl)
    · exact (hcop q).symm
    · exact hcop p
    exact (Nat.coprime_primes (hs _ p.property).1 (hs _ q.property).1).mpr
      (fun he => h (congrArg some (Subtype.ext he)))
  obtain ⟨q, hq⟩ := Nat.chineseRemainderOfFinset y m univ hpos pp
  have hm : matchesClass hs a q := by
    rw [matchesClass_iff]
    constructor
    · exact ((ZMod.natCast_eq_natCast_iff q (a.1 : ZMod 8).val 8).mpr
        (hq none (mem_univ _))).trans (ZMod.natCast_zmod_val _)
    intro p
    let : Fact p.val.Prime := ⟨(hs _ p.property).1⟩
    have he : (q : ZMod p.val) = ↑(z p) :=
      ((ZMod.natCast_eq_natCast_iff q (z p : ZMod p.val).val p.val).mpr
        (hq (some p) (mem_univ _))).trans (ZMod.natCast_zmod_val _)
    unfold legendreAt legendreSym
    rw [Int.cast_natCast, he]
    exact congrArg Units.val (hz p)
  obtain ⟨u, _, hu⟩ := hm
  exact ⟨u, hu⟩

end TwistCompatibility.Elliptic.Analytic
