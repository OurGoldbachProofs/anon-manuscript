import CondensedCrown.EndThin
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-! All nonzero algebraic two-sided ideals are powers of the scalar prime.
No closedness assumption is imposed on ideals. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


lemma scalar_move (p k : ℕ) (x y : Algebra p) :
    x * ((p : Algebra p)^k * y) = (p : Algebra p)^k * (x*y) := by
  have hc : Commute ((p : Algebra p)^k) x := (Nat.cast_commute p x).pow_left k
  rw [← mul_assoc,← hc.eq,mul_assoc]

def powerIdeal (p k : ℕ) : TwoSidedIdeal (Algebra p) :=
  TwoSidedIdeal.mk' {x | multipleAt k x}
    ⟨0,(mul_zero _).symm⟩
    (by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x+y,(mul_add _ _ _).symm⟩)
    (by
      rintro _ ⟨x,rfl⟩
      exact ⟨-x,(mul_neg _ _).symm⟩)
    (by
      rintro x _ ⟨y,rfl⟩
      exact ⟨x*y,scalar_move p k x y⟩)
    (by
      rintro _ y ⟨x,rfl⟩
      exact ⟨x*y,mul_assoc _ _ _⟩)

theorem mem_power {x : Algebra p} {k : ℕ} : x ∈ powerIdeal p k ↔ multipleAt k x :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

lemma base_power (x : Algebra p) : multipleAt 0 x := ⟨x,by rw [pow_zero,one_mul]⟩

lemma raise_power {x : Algebra p} {k : ℕ} (h : multipleAt 1 x) :
    multipleAt (k+1) ((p : Algebra p)^k * x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨y,by rw [pow_one,pow_succ,mul_assoc]⟩

lemma lower_power {x : Algebra p} {k : ℕ} (h : multipleAt (k+1) x) : multipleAt k x := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨p*y,by rw [pow_succ,mul_assoc]⟩

variable [Fact p.Prime]

lemma extract_power (I : TwoSidedIdeal (Algebra p)) {x : Algebra p} (h : x ∈ I) (k : ℕ)
    (hk : multipleAt k x) (hbad : ¬ multipleAt (k+1) x) : (p : Algebra p)^k ∈ I := by
  obtain ⟨y,rfl⟩ := hk
  obtain ⟨a,b,he⟩ := full y (fun hy => hbad (raise_power hy))
  have hI := I.mul_mem_right _ b (I.mul_mem_left a _ h)
  rw [scalar_move,mul_assoc,he,mul_one] at hI
  exact hI

lemma first_power (I : TwoSidedIdeal (Algebra p)) (hI : I ≠ ⊥) :
    ∃ k : ℕ, (∀ x ∈ I, multipleAt k x) ∧ ∃ x ∈ I, ¬ multipleAt (k+1) x := by
  classical
  have hex : ∃ k : ℕ, ∃ x ∈ I, ¬ multipleAt (k+1) x := by
    by_contra! h
    apply hI
    apply TwoSidedIdeal.ext
    intro x
    rw [TwoSidedIdeal.mem_bot]
    constructor
    · intro hx
      apply separated
      rintro (_|k)
      · exact base_power _
      exact h k x hx
    rintro rfl
    exact I.zero_mem
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  intro x hx
  cases e : Nat.find hex with
  | zero => exact base_power x
  | succ k =>
    by_contra h
    have hle := Nat.find_min' hex (m := k) ⟨x,hx,h⟩
    omega

theorem classification (I : TwoSidedIdeal (Algebra p)) (hI : I ≠ ⊥) :
    ∃ k : ℕ, I = powerIdeal p k := by
  obtain ⟨k,ha,x,hx,hbad⟩ := first_power I hI
  have hk := extract_power I hx k (ha x hx) hbad
  refine ⟨k,TwoSidedIdeal.ext (fun y => ?_)⟩
  rw [mem_power]
  refine ⟨ha y,?_⟩
  rintro ⟨z,rfl⟩
  exact I.mul_mem_right _ _ hk

theorem prime_proper (p : ℕ) [Fact p.Prime] : ¬ multipleAt 1 (1 : Algebra p) := by
  have hp := (Fact.out : p.Prime).two_le
  intro h
  have e : operate p 1 = 1 := map_one _
  rw [← e,multiple_iff] at h
  obtain ⟨N,hN⟩ := h
  have hh := hN N le_rfl N
  have hcell : cell (raw (1 : matrices p)) N N = 1 := by
    apply End.ext
    change single _ N ≫ 𝟙 _ ≫ coord _ N = _
    rw [Category.id_comp,single_coord,ite_eq_left rfl]
    rfl
  rw [hcell,map_one] at hh
  let : Fact (1 < place (fixedBase p) 1) :=
    ⟨by rw [place_power,pow_one]; exact hp⟩
  exact one_ne_zero hh

theorem power_strict (p k : ℕ) [Fact p.Prime] :
    powerIdeal p (k+1) < powerIdeal p k := by
  refine lt_of_le_not_ge (TwoSidedIdeal.le_iff.mpr (fun _ h =>
    mem_power.mpr (lower_power (mem_power.mp h)))) ?_
  intro h
  have e : (p : Algebra p)^k ∈ powerIdeal p k := mem_power.mpr ⟨1,(mul_one _).symm⟩
  obtain ⟨x,hx⟩ := mem_power.mp (TwoSidedIdeal.le_iff.mp h e)
  apply prime_proper p
  refine ⟨x,sub_eq_zero.mp (cancel_scalar k ?_)⟩
  rw [mul_sub,mul_one,← mul_assoc,← pow_add,hx,sub_self]

theorem power_nonzero (p k : ℕ) [Fact p.Prime] : powerIdeal p k ≠ ⊥ :=
  ne_bot_of_gt (power_strict p k)

end CondensedCrown.Corona
