import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- A residue, followed by its modulus. The residue need not be reduced. -/
abbrev Class := ℕ × ℕ

def Proper (L : List Class) : Prop := ∀ c ∈ L, 2 ≤ c.2

def Distinct (L : List Class) : Prop := (L.map Prod.snd).Nodup

def Covers (L : List Class) : Prop :=
  ∀ n : ℕ, ∃ c ∈ L, n % c.2 = c.1 % c.2

def CoversInt (L : List Class) : Prop :=
  ∀ z : ℤ, ∃ c ∈ L, z % (c.2 : ℤ) = (c.1 : ℤ) % (c.2 : ℤ)

def period (L : List Class) : ℕ := (L.map Prod.snd).foldr Nat.lcm 1

def uncovered (L : List Class) (Q : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun n => ∀ c ∈ L, n % c.2 ≠ c.1 % c.2)

def density (L : List Class) (Q : ℕ) : ℚ := (uncovered L Q).card / (Q : ℚ)

/-- Count positions in the list, even if the corresponding classes coincide. -/
def classCount (L : List Class) (n : ℕ) : ℕ :=
  L.countP (fun c => n % c.2 == c.1 % c.2)

def classCountInt (L : List Class) (z : ℤ) : ℕ :=
  L.countP (fun c => z % (c.2 : ℤ) == (c.1 : ℤ) % (c.2 : ℤ))

def ExactCover (L : List Class) : Prop := ∀ n : ℕ, classCount L n = 1

def DisjointClasses (L : List Class) : Prop := ∀ n : ℕ, classCount L n ≤ 1

def reciprocalSum (L : List Class) : ℚ := (L.map (fun c => 1 / (c.2 : ℚ))).sum

theorem period_cons (c : Class) (L : List Class) :
    period (c :: L) = Nat.lcm c.2 (period L) := rfl

theorem modulus_dvd_period {L : List Class} {c : Class} (hc : c ∈ L) : c.2 ∣ period L := by
  induction L with
  | nil => simp at hc
  | cons d L ih =>
    rw [period_cons]
    rcases List.mem_cons.mp hc with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem period_dvd_of_dvd {L : List Class} {Q : ℕ} (h : ∀ c ∈ L, c.2 ∣ Q) :
    period L ∣ Q := by
  induction L with
  | nil => exact one_dvd Q
  | cons d L ih =>
    rw [period_cons]
    exact Nat.lcm_dvd (h d List.mem_cons_self) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem period_pos {L : List Class} (hp : Proper L) : 0 < period L := by
  induction L with
  | nil => exact Nat.one_pos
  | cons c L ih =>
    rw [period_cons]
    exact Nat.lcm_pos (lt_of_lt_of_le (by decide) (hp c List.mem_cons_self))
      (ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)))

theorem classCount_cons (n : ℕ) (c : Class) (L : List Class) :
    classCount (c :: L) n =
      classCount L n + if n % c.2 = c.1 % c.2 then 1 else 0 := by
  simp only [classCount, List.countP_cons, beq_iff_eq]

theorem classCount_mod {L : List Class} {Q : ℕ} (h : ∀ c ∈ L, c.2 ∣ Q) (n : ℕ) :
    classCount L (n % Q) = classCount L n := by
  apply List.countP_congr
  intro c hc
  rw [Nat.mod_mod_of_dvd _ (h c hc)]

theorem classCountInt_mod {L : List Class} (hp : Proper L) (z : ℤ) :
    classCount L (z % (period L : ℤ)).toNat = classCountInt L z := by
  apply List.countP_congr
  intro c hc
  have hQ : (period L : ℤ) ≠ 0 := by exact_mod_cast (period_pos hp).ne'
  have hd : (c.2 : ℤ) ∣ (period L : ℤ) := Int.natCast_dvd_natCast.mpr (modulus_dvd_period hc)
  rw [beq_iff_eq, beq_iff_eq, ← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQ), Int.emod_emod_of_dvd _ hd]

theorem classCountInt_natCast (L : List Class) (n : ℕ) :
    classCountInt L n = classCount L n := by
  apply List.countP_congr
  intro c _
  simp only [beq_iff_eq, ← Int.natCast_emod, Int.natCast_inj]

theorem covers_iff_count (L : List Class) : Covers L ↔ ∀ n, 1 ≤ classCount L n := by
  simp [Covers, classCount]

theorem covers_iff_int {L : List Class} (hp : Proper L) : Covers L ↔ CoversInt L := by
  have hi : CoversInt L ↔ ∀ z, 0 < classCountInt L z := by
    simp [CoversInt, classCountInt, List.countP_pos_iff]
  rw [hi, covers_iff_count]
  exact ⟨fun h z => (classCountInt_mod hp z) ▸ h _, fun h n => (classCountInt_natCast L n) ▸ h _⟩

theorem exactCover_iff_int {L : List Class} (hp : Proper L) :
    ExactCover L ↔ ∀ z : ℤ, classCountInt L z = 1 := by
  constructor
  · intro h z
    rw [← classCountInt_mod hp, h]
  · intro h n
    rw [← classCountInt_natCast, h]

theorem exactCover_iff (L : List Class) :
    ExactCover L ↔ Covers L ∧ DisjointClasses L := by
  rw [covers_iff_count]
  exact ⟨fun h => ⟨fun n => (h n).ge, fun n => (h n).le⟩,
    fun h n => le_antisymm (h.2 n) (h.1 n)⟩

theorem uncovered_iff {L : List Class} {Q n : ℕ} :
    n ∈ uncovered L Q ↔ n < Q ∧ classCount L n = 0 := by
  simp [uncovered, classCount, List.countP_eq_zero]

theorem uncovered_nonempty_iff {L : List Class} {Q : ℕ} (hQ : 0 < Q)
    (h : ∀ c ∈ L, c.2 ∣ Q) : (uncovered L Q).Nonempty ↔ ¬Covers L := by
  rw [covers_iff_count]
  constructor
  · rintro ⟨n, hn⟩ ha
    exact Nat.ne_of_gt (ha n) (uncovered_iff.mp hn).2
  · intro hn
    obtain ⟨n, hn⟩ := not_forall.mp hn
    exact ⟨n % Q, uncovered_iff.mpr ⟨Nat.mod_lt _ hQ, (classCount_mod h n).trans (by omega)⟩⟩

theorem positive_density_iff {L : List Class} (hp : Proper L) :
    0 < density L (period L) ↔ ¬Covers L := by
  have hQ := period_pos hp
  have hQ' : (0 : ℚ) < period L := by exact_mod_cast hQ
  rw [density, lt_div_iff₀ hQ', zero_mul, Nat.cast_pos, Finset.card_pos]
  exact uncovered_nonempty_iff hQ (fun _ h => modulus_dvd_period h)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.period_cons
#print axioms OddCoveringSystemsDistortion.modulus_dvd_period
#print axioms OddCoveringSystemsDistortion.period_dvd_of_dvd
#print axioms OddCoveringSystemsDistortion.period_pos
#print axioms OddCoveringSystemsDistortion.classCount_cons
#print axioms OddCoveringSystemsDistortion.classCount_mod
#print axioms OddCoveringSystemsDistortion.classCountInt_mod
#print axioms OddCoveringSystemsDistortion.classCountInt_natCast
#print axioms OddCoveringSystemsDistortion.covers_iff_count
#print axioms OddCoveringSystemsDistortion.covers_iff_int
#print axioms OddCoveringSystemsDistortion.exactCover_iff_int
#print axioms OddCoveringSystemsDistortion.exactCover_iff
#print axioms OddCoveringSystemsDistortion.uncovered_iff
#print axioms OddCoveringSystemsDistortion.uncovered_nonempty_iff
#print axioms OddCoveringSystemsDistortion.positive_density_iff
