import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers

abbrev Circle := AddCircle (1 : ℚ)
abbrev ZeroCycle (P : Type*) := P →₀ ℤ

variable {P : Type*} {G : Type*} [AddCommGroup G]

def weight (u : P → G) : ZeroCycle P →+ G :=
  Finsupp.liftAddHom fun a => AddMonoidHom.mk' (fun n : ℤ => n • u a) (by
    intro m n
    exact add_zsmul _ _ _)

theorem weight_single (u : P → G) (a : P) (n : ℤ) :
    weight u (Finsupp.single a n) = n • u a := by
  rw [weight, Finsupp.liftAddHom_apply_single]
  rfl

def degree (d : P → ℕ) : ZeroCycle P →+ ℤ := weight (fun p => (d p : ℤ))

theorem degree_formula (d : P → ℕ) (z : ZeroCycle P) :
    degree d z = ∑ p ∈ z.support, z p * (d p : ℤ) := by
  simp [degree, weight, Finsupp.liftAddHom_apply, Finsupp.sum]

theorem degree_point (d : P → ℕ) (p : P) :
    degree d (Finsupp.single p 1) = d p := by rw [degree, weight_single, one_smul]

theorem image_generator (d : P → ℕ) :
    ∃ m : ℕ, ∀ n : ℤ, (∃ z, degree d z = n) ↔ (m : ℤ) ∣ n := by
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_generator (α := (degree d).range)
  refine ⟨a.val.natAbs, fun n => ?_⟩
  rw [Int.natAbs_dvd]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ⟨n,h⟩)
    exact ⟨k, by simpa [mul_comm] using congrArg Subtype.val hk.symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨z,hz⟩ := a.property
    exact ⟨k • z, by rw [map_zsmul,hz,zsmul_eq_mul,Int.cast_id,mul_comm]⟩

def index (d : P → ℕ) : ℕ := (image_generator d).choose

theorem exists_degree (d : P → ℕ) (n : ℤ) :
    (∃ z, degree d z = n) ↔ (index d : ℤ) ∣ n := (image_generator d).choose_spec n

theorem index_dvd (d : P → ℕ) (p : P) : index d ∣ d p :=
  Int.natCast_dvd_natCast.mp ((exists_degree d _).mp ⟨_,degree_point d p⟩)

theorem index_positive (d : P → ℕ) (p : P) (hp : 0 < d p) : 0 < index d :=
  Nat.pos_of_dvd_of_pos (index_dvd d p) hp

theorem dvd_index {m : ℕ} {d : P → ℕ} (h : ∀ p, m ∣ d p) : m ∣ index d := by
  obtain ⟨z,hz⟩ := (exists_degree d (index d)).mpr dvd_rfl
  apply Int.natCast_dvd_natCast.mp
  rw [← hz, degree_formula]
  exact Finset.dvd_sum fun p _ => dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (h p)) _

theorem index_one_iff (d : P → ℕ) : index d = 1 ↔ ∃ z, degree d z = 1 := by
  rw [exists_degree, Int.natCast_dvd]
  simp

def fraction (m : ℕ) [NeZero m] : ZMod m →+ Circle :=
  ZMod.lift m ⟨AddMonoidHom.mk' (fun j => ↑(j / m : ℚ)) (by simp [add_div]),
    by simp⟩

variable {m : ℕ} [NeZero m]

theorem fraction_val (c : ZMod m) : fraction m c = ↑(c.val / m : ℚ) := by
  have h (j : ℤ) : fraction m (j : ZMod m) = ↑(j / m : ℚ) := by simp [fraction]
  simpa using h c.val

theorem fraction_nat (m : ℕ) [NeZero m] (n : ℕ) :
    fraction m n = ↑(n / m : ℚ) := by
  have h (j : ℤ) : fraction m (j : ZMod m) = ↑(j / m : ℚ) := by simp [fraction]
  simpa using h n

theorem fraction_injective (m : ℕ) [NeZero m] : Function.Injective (fraction m) := by
  intro x y hxy
  have h : (0 : ℚ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [fraction_val, fraction_val, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj₀ h.ne', Nat.cast_inj, (ZMod.val_injective m).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one h, Nat.cast_lt] using ZMod.val_lt _⟩

theorem fraction_zero (m : ℕ) [NeZero m] (k : ℕ) :
    (↑(k / m : ℚ) : Circle) = 0 ↔ m ∣ k := by
  rw [← fraction_nat, map_eq_zero_iff _ (fraction_injective m), ZMod.natCast_eq_zero_iff]

/-- Local degrees and invariant values, with finite support in the base places.
Each fibre can have its own number of places. -/
structure Splitting (P : Type*) (d : P → ℕ) where
  places : Finset ℕ
  count : P → ℕ → ℕ
  localDeg : (p : P) → (v : ℕ) → Fin (count p v) → ℕ
  positive : ∀ p v w, 0 < localDeg p v w
  sum_deg : ∀ p v, ∑ w, localDeg p v w = d p
  inv : (p : P) → (v : ℕ) → Fin (count p v) → Circle
  support : ∀ p v, v ∉ places → ∀ w, inv p v w = 0

namespace Splitting
variable {d : P → ℕ} (A : Splitting P d)

def traceAt (p : P) (v : ℕ) : Circle := ∑ w, A.inv p v w

def evalPoint (p : P) : Circle := ∑ v ∈ A.places, A.traceAt p v

def BM_pairing : ZeroCycle P →+ Circle := weight A.evalPoint

def Scales (b : ℕ → Circle) : Prop :=
  ∀ p v w, A.inv p v w = A.localDeg p v w • b v

theorem trace_formula {b : ℕ → Circle} (h : A.Scales b) (p : P) (v : ℕ) :
    A.traceAt p v = d p • b v := by
  unfold Scales at h
  simp only [traceAt, h, ← Finset.sum_smul, A.sum_deg]

theorem constant_evaluation {b : ℕ → Circle} (h : A.Scales b) (z : ZeroCycle P) :
    A.BM_pairing z = degree d z • ∑ v ∈ A.places, b v := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zsmul]
  | single p n =>
    rw [BM_pairing, weight_single, degree, weight_single, evalPoint]
    simp only [A.trace_formula h, ← Finset.smul_sum, zsmul_eq_mul, Int.cast_id, mul_smul, natCast_zsmul]

theorem obstruction {b : ℕ → Circle} {c : ℕ} (hc : m.Coprime c)
    (h : A.Scales b) (hs : ∑ v ∈ A.places, b v = ↑(c / m : ℚ))
    (recip : ∀ p, A.evalPoint p = 0) :
    m ∣ index d ∧ ∀ z, (m : ℤ) ∣ degree d z := by
  have hd (p : P) : m ∣ d p := by
    have he := A.constant_evaluation h (Finsupp.single p 1)
    rw [BM_pairing, weight_single, one_smul, recip, degree_point, hs, natCast_zsmul,
      ← fraction_nat, ← map_nsmul, nsmul_eq_mul, ← Nat.cast_mul, fraction_nat] at he
    exact hc.dvd_of_dvd_mul_right ((fraction_zero m _).mp he.symm)
  exact ⟨dvd_index hd, fun z => dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_index hd))
    ((exists_degree d _).mp ⟨z,rfl⟩)⟩

end Splitting

end OddOrderTranscendentalBrauerAndEnriquesTowers
end
