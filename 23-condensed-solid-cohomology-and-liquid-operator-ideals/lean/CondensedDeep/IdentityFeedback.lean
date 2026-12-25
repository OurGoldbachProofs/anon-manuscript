import CondensedDeep.IdentityResult
import CondensedDeep.IdentityBootstrap

/-! Feeding arbitrary finite identity bounds back into the rank layers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Feedback
open Envelope Layers
open Bootstrap

def select (a : ℝ) (r l : ℕ) :=
  ⌊(r:ℝ) * Envelope.threshold a ((l:ℝ)/r)⌋₊

def supply (a C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (u : ℝ),
    n ≤ Fintype.card D ∧ 0 ≤ u ∧ HalfCost (eye (ι := D)) u ∧ u ≤ C*(n:ℝ)^(2-a)

def price (r : ℕ) (C : ℝ) := 4*(2*((r:ℝ)^2)+104)*C

variable {r l t q : ℕ} {a C : ℝ}

lemma select_le (a : ℝ) (hr : 1 ≤ r) (l : ℕ) : select a r l ≤ l := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  refine Nat.floor_le_of_le ?_
  unfold Envelope.threshold
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le).trans_eq (by field_simp)

lemma ratio (ha : 7/18 ≤ a) (ha' : a ≤ 2/5) (hl : l ≤ r) (hr : 1 ≤ r) :
    (select a r l:ℝ)/r ≤ Envelope.threshold a ((l:ℝ)/r) ∧
    Envelope.threshold a ((l:ℝ)/r) ≤ (select a r l:ℝ)/r + 1/(r:ℝ) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have ht := (threshold_mem ha ha' (show 0 ≤ (l:ℝ)/r by positivity)
    ((div_le_one hp).mpr (by exact_mod_cast hl))).1
  rw [div_le_iff₀ hp,← add_div,le_div_iff₀ hp,mul_comm _ (r:ℝ)]
  exact ⟨Nat.floor_le (mul_nonneg hp.le ht),(Nat.lt_floor_add_one _).le⟩

theorem feedback_degree (ha : 7/18 ≤ a) (ha' : a ≤ 2/5)
    (hr : 1 ≤ r) (hl : l ≤ r) (ht : t ≤ select a r l) :
    2*(((l-t)*(2*r-l+t):ℕ):ℝ) + (saving l (2*r-l) t:ℝ)*(2-a)+1 +
      Degree.expon l (select a r l) t ≤ width a r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have he := ratio ha ha' hl hr
  have h₁ := rounded_bound ha ha' hp (by positivity : 0 ≤ (l:ℝ)/r)
    ((div_le_one hp).mpr (by exact_mod_cast hl)) (by positivity : 0 ≤ (t:ℝ)/r)
    (by positivity) he.1 he.2
  unfold budget at h₁
  field_simp at h₁
  have h₂ := Nat.lt_floor_add_one (peak a*(r:ℝ)^2)
  have ht' := ht.trans (select_le a hr l)
  have hu : l ≤ 2*r-l := by omega
  unfold Degree.expon saving width
  rw [Nat.cast_mul,Nat.cast_sub ht',Nat.cast_add,Nat.cast_sub (by omega : l ≤ 2*r)]
  rw [Nat.cast_mul t,Nat.cast_add,Nat.cast_sub hu,Nat.cast_sub (by omega : l ≤ 2*r)]
  push_cast
  linarith only [h₁,h₂]

lemma price_nn (hC : 0 ≤ C) (r : ℕ) : 0 ≤ price r C := by
  unfold price
  positivity

theorem acquired (hs : supply a C) (hq : 11 ≤ q) (e s r : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (z : ℝ),
      q^s ≤ Fintype.card D ∧ 0 ≤ z ∧ HalfCost (eye (ι := D)) z ∧
        (2*((q^e : ℕ):ℝ))^2 * (((Blocks.width q (r^2):ℝ)+1)*u) * z ≤
          price r C * (q:ℝ)^(2*(e:ℝ)+(s:ℝ)*(2-a)+1) * u := by
  have hq₀ : 0 < q := by omega
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq₀
  obtain ⟨D,ft,de,z,hD,hz,hi,hb⟩ := hs (q^s) (pow_pos hq₀ _)
  refine ⟨D,ft,de,z,hD,hz,hi,?_⟩
  have hl : (Blocks.width q (r^2):ℝ)+1 ≤ (2*(r:ℝ)^2+104)*(q:ℝ) := by
    unfold Blocks.width
    push_cast
    have : 11 ≤ (q:ℝ) := by exact_mod_cast hq
    linarith
  calc
    _ ≤ (2*((q^e : ℕ):ℝ))^2 * (((2*(r:ℝ)^2+104)*(q:ℝ))*u) * (C*((q^s:ℕ):ℝ)^(2-a)) := by
      gcongr
    _ = _ := by
      rw [Nat.cast_pow,Nat.cast_pow,Real.rpow_add hq' _ 1,Real.rpow_add hq' (2*(e:ℝ)),
        Real.rpow_one,Real.rpow_natCast_mul hq'.le s,mul_comm (2:ℝ) (e:ℝ),
        Real.rpow_natCast_mul hq'.le e,Real.rpow_two]
      unfold price
      ring

theorem feedback_fee (ha : 7/18 ≤ a) (ha' : a ≤ 2/5)
    (hC : 0 ≤ C) (hs : supply a C) (hq : 11 ≤ q) (hr : 1 ≤ r)
    (hl : l ≤ r) (ht : t ≤ select a r l) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (z : ℝ),
      q^(saving l (2*r-l) t) ≤ Fintype.card D ∧ 0 ≤ z ∧ HalfCost (eye (ι := D)) z ∧
        fee q l (2*r-l) (select a r l) t (Blocks.width q (r^2)) z ≤
          price r C * (q:ℝ)^(width a r) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hp : 0 < (q:ℝ) := by linarith
  obtain ⟨D,ft,de,z,h₁,h₂,h₃,h₄⟩ := acquired hs hq ((l-t)*(2*r-l+t))
    (saving l (2*r-l) t) r (size_pos hq' l (select a r l) t).le
  refine ⟨D,ft,de,z,h₁,h₂,h₃,h₄.trans ?_⟩
  rw [Degree.size_exact hp (select_le a hr l),mul_assoc,← Real.rpow_add hp,
    ← Real.rpow_natCast (q:ℝ) (width _ _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (feedback_degree ha ha' hr hl ht)) (price_nn hC _)

end CondensedDeep.Feedback
