import QuadraticFormsAndSpinorGenera.Window
import QuadraticFormsAndSpinorGenera.SpinorClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Window

open Ternary

variable {a k r s X H : ℕ}


def Batch (a k X H : ℕ) (U : List ℕ) : Prop :=
  U.length = k ∧ U.Nodup ∧ ∀ p ∈ U, p.Prime ∧ p % 8 = a ∧ X < p ∧ p ≤ X+H

theorem batch (h : k ≤ (candidates a X H).card) : ∃ U, Batch a k X H U := by
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨S.toList,S.length_toList.trans hc,S.nodup_toList,
    fun p hp => (mem_candidates p).mp (hs (Finset.mem_toList.mp hp))⟩

theorem choose_batches (room : Room (r+s) X H) (h₃ : Endpoints 3 X H) (h₅ : Endpoints 5 X H) :
    ∃ U V, Batch 3 r X H U ∧ Batch 5 s X H V ∧ (U++V).Nodup ∧ (U++V).length = r+s := by
  obtain ⟨U,hu⟩ := batch ((Nat.le_add_right r s).trans (capacity room h₃))
  obtain ⟨V,hv⟩ := batch ((Nat.le_add_left s r).trans (capacity room h₅))
  refine ⟨U,V,hu,hv,List.nodup_append.mpr ⟨hu.2.1,hv.2.1,?_⟩,?_⟩
  · rintro p hp q hq rfl
    have h₁ := (hu.2.2 p hp).2.1
    have h₂ := (hv.2.2 p hq).2.1
    omega
  · rw [List.length_append,hu.1,hv.1]

theorem lower_product (U : List ℕ) (h : ∀ p ∈ U, X < p) :
    (X+1) ^ U.length ≤ U.prod := by
  induction U with
  | nil => simp
  | cons p U ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem inert_parity (U : List ℕ) (h : ∀ p ∈ U, p % 8 = 3) :
    U.prod % 4 = 1 + 2 * (U.length % 2) := by
  induction U with
  | nil => rfl
  | cons p U ih =>
    have hp := h p (by simp)
    have h₀ : p % 4 = 3 := by omega
    rw [List.length_cons,List.prod_cons,Nat.mul_mod,h₀,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    omega

variable {U V : List ℕ}

theorem batch_five (h : Batch 5 k X H V) :
    ∀ p ∈ V, p % 4 = 1 ∧ p.Prime := by
  intro p hp
  obtain ⟨pr,h₅,_⟩ := h.2.2 p hp
  exact ⟨by omega,pr⟩

theorem product_code (hu : Batch 3 r X H U) (hv : Batch 5 s X H V) :
    (U++V).prod % 4 = 1 + 2 * (r % 2) := by
  have h₃ := inert_parity U (fun p hp => (hu.2.2 p hp).2.1)
  have h₅ := (split_product V (batch_five hv)).1
  rw [List.prod_append,Nat.mul_mod,h₃,h₅,hu.1]
  omega

theorem product_odd (hu : Batch 3 r X H U) (hv : Batch 5 s X H V) :
    (U++V).prod % 2 = 1 := by
  have := product_code hu hv
  omega

theorem primitive_code (hu : Batch 3 r X H U) (hv : Batch 5 s X H V) :
    PrimitiveSpinorSquare (U++V).prod ↔ Odd r := by
  rw [primitive_odd_iff _ (product_odd hu hv), product_code hu hv, Nat.odd_iff]
  omega

theorem unrestricted_code (hu : Batch 3 r X H U) (hv : Batch 5 s X H V) :
    SpinorSquare (U++V).prod ↔ 0 < r := by
  constructor
  · intro h
    by_contra! hr
    have hz := List.length_eq_zero_iff.mp (hu.1.trans (Nat.eq_zero_of_le_zero hr))
    rw [hz,List.nil_append] at h
    exact spinor_miss _ (batch_five hv) h
  · intro hr
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil U
      (List.ne_nil_of_length_pos (by rwa [hu.1]))
    obtain ⟨pr,h₃,_⟩ := hu.2.2 p hp
    refine (spinor_odd_iff _ (product_odd hu hv)).mpr ⟨p,pr,by omega,?_⟩
    exact List.dvd_prod (List.mem_append.mpr (Or.inl hp))

theorem root_height (hu : Batch 3 r X H U) (hv : Batch 5 s X H V) :
    (X+1) ^ (2*(r+s)) ≤ (U++V).prod ^ 2 := by
  rw [mul_comm 2, pow_mul]
  apply Nat.pow_le_pow_left
  rw [← hu.1, ← hv.1, ← List.length_append]
  apply lower_product
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact (hu.2.2 p h).2.2.1
  · exact (hv.2.2 p h).2.2.1

/-- All square targets are locally soluble and represented by the companion.
Multiplication by seven destroys dyadic solubility. For the original
lattice, the primitive criterion and the unrestricted criterion differ. -/
def Classification (m r : ℕ) : Prop :=
  (¬ ∃ x y z : ℤ_[2], L x y z = 7 * (m : ℤ_[2]) ^ 2) ∧
  (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y z : ℤ_[p], L x y z = (m : ℤ_[p]) ^ 2) ∧
  (∃ x y z : ℝ, L x y z = (m : ℝ) ^ 2) ∧ K (m : ℤ) 0 0 = (m : ℤ) ^ 2 ∧
  (PrimitiveSpinorSquare m ↔ Odd r) ∧ (SpinorSquare m ↔ 0 < r) ∧
  ((∃ x y z : ℤ, L x y z = (m : ℤ) ^ 2) ↔ 0 < r)

theorem classify (hu : Batch 3 r X H U) (hv : Batch 5 s X H V) :
    Classification (U++V).prod r := by
  have hm := product_odd hu hv
  have h := unrestricted_code hu hv
  exact ⟨seven_obstruction _ hm, fun p _ => padic_square p _, real_square _,
    companion_square _, primitive_code hu hv,h,(spinor_regular_on_odd_squares _ hm).symm.trans h⟩

/-- Any prescription with r inert and s split primes, including either count zero. -/
theorem prescribe (room : Room (r+s) X H) (h₃ : Endpoints 3 X H) (h₅ : Endpoints 5 X H) :
    ∃ U V, Batch 3 r X H U ∧ Batch 5 s X H V ∧ (U++V).Nodup ∧ (U++V).length = r+s ∧
      (X+1) ^ (2*(r+s)) ≤ (U++V).prod ^ 2 ∧ Classification (U++V).prod r := by
  obtain ⟨A,B,ha,hb,hc,hd⟩ := choose_batches room h₃ h₅
  exact ⟨A,B,ha,hb,hc,hd,root_height ha hb,classify ha hb⟩

/-- Restriction of the primitive spinor target set to odd squares. -/
def primitiveTargets (t : ℕ) : Prop :=
  ∃ m : ℕ, t = m ^ 2 ∧ m % 2 = 1 ∧ PrimitiveSpinorSquare m

theorem threshold_zero : Interfaces.DukeSchulzePillot L primitiveTargets {2} 0 0 := by
  rintro t _ _ ⟨m,rfl,hm,hp⟩
  rw [Nat.cast_pow]
  exact inert_hit ((primitive_odd_iff m hm).mp hp)

variable {N : ℕ} {q : ℤ → ℤ → ℤ → ℤ}

theorem threshold_hit (dsp : Interfaces.DukeSchulzePillot q primitiveTargets {2} 0 N)
    (hu : Batch 3 r X H U) (hv : Batch 5 s X H V)
    (odd : Odd r) (large : N < (X+1) ^ (2*(r+s))) :
    ∃ x y z : ℤ, q x y z = ((U++V).prod : ℤ) ^ 2 := by
  rw [← Nat.cast_pow]
  have hm := product_odd hu hv
  apply dsp _ (large.trans_le (root_height hu hv)) _
    ⟨_,rfl,hm,(primitive_code hu hv).mpr odd⟩
  intro p hp
  rw [Finset.mem_singleton] at hp
  subst p
  have hh : ¬ 2 ∣ (U++V).prod ^ 2 :=
    fun h => (show ¬ 2 ∣ (U++V).prod by omega) (Nat.prime_two.dvd_of_dvd_pow h)
  rw [Nat.padicValNat_def,multiplicity_eq_zero_of_not_dvd hh]

/-- The class of a ternary lattice may be changed while retaining its
primitive spinor input. One inert factor and all split factors already
suffice at the indicated threshold, even for an even number of inert factors. -/
theorem threshold_scaled (dsp : Interfaces.DukeSchulzePillot q primitiveTargets {2} 0 N)
    (scale : ∀ c x y z : ℤ, q (c*x) (c*y) (c*z) = c^2 * q x y z)
    (hu : Batch 3 r X H U) (hv : Batch 5 s X H V)
    (pos : 0 < r) (large : N < (X+1) ^ (2*(1+s))) :
    ∃ x y z : ℤ, q x y z = ((U++V).prod : ℤ) ^ 2 := by
  cases U with
  | nil => have h := hu.1; simp at h; omega
  | cons p W =>
    have hp : Batch 3 1 X H [p] :=
      ⟨rfl, by simp, by
        intro a ha
        rw [List.mem_singleton.mp ha]
        exact hu.2.2 p (by simp)⟩
    obtain ⟨x,y,z,he⟩ := threshold_hit dsp hp hv (by decide) large
    refine ⟨W.prod*x,W.prod*y,W.prod*z,?_⟩
    rw [scale, he]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul]
    ring

theorem threshold_prescribe (dsp : Interfaces.DukeSchulzePillot q primitiveTargets {2} 0 N)
    (scale : ∀ c x y z : ℤ, q (c*x) (c*y) (c*z) = c^2 * q x y z)
    (room : Room (r+s) X H) (h₃ : Endpoints 3 X H) (h₅ : Endpoints 5 X H)
    (pos : 0 < r) (large : N < (X+1) ^ (2*(1+s))) :
    ∃ U V, Batch 3 r X H U ∧ Batch 5 s X H V ∧ (U++V).Nodup ∧
      Classification (U++V).prod r ∧ ∃ x y z : ℤ, q x y z = ((U++V).prod : ℤ) ^ 2 := by
  obtain ⟨A,B,ha,hb,hc,_⟩ := choose_batches room h₃ h₅
  exact ⟨A,B,ha,hb,hc,classify ha hb,threshold_scaled dsp scale ha hb pos large⟩

end Window
end QuadraticFormsAndSpinorGenera
