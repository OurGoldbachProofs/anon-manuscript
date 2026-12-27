module
public import LorentzianMatroidExpansion.RainbowLawRayleigh

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.RainbowLaw
open Finset hiding diag
open Capacity

variable {C E : Type} [DecidableEq C] (c : E → C) (w x : Vec E)

def entry (b : C) (i : E) : ℝ := if c i = b then x i * w i else 0

theorem row_sum [Fintype E] (b : C) : ∑ i, entry c w x b i = mass c w x b := by
  simp only [entry, mass, sum_filter]



def weight [Fintype C] (f : C → E) := ∏ b, entry c w x b (f b)

theorem color [Fintype C] {f : C → E} (hf : weight c w x f ≠ 0) (b : C) : c (f b) = b := by
  by_contra h
  exact hf (prod_eq_zero (mem_univ b) (by simp [entry, h]))

theorem occurrence [Fintype C] {f : C → E} (hf : weight c w x f ≠ 0) (i : E) :
    i ∈ Set.range f ↔ f (c i) = i := by
  constructor
  · rintro ⟨b,rfl⟩
    rw [color c w x hf b]
  exact fun h => ⟨_,h⟩

theorem weight_nonneg [Fintype C] (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (f : C → E) :
    0 ≤ weight c w x f := by
  apply prod_nonneg
  intro b _
  unfold entry
  split
  · exact mul_nonneg (hx _) (hw _)
  exact le_rfl

variable [Fintype E]

theorem partition_function [Fintype C] :
    ∑ f, weight c w x f = eval (rows c w univ) (Fintype.card C) x := by
  unfold weight
  rw [← Fintype.prod_sum (entry c w x), ← card_univ, value]
  exact prod_congr rfl fun b _ => row_sum c w x b

open scoped Classical in
def event [Fintype C] (P : C → E → Prop) : ℝ :=
  ∑ f, if ∀ b, P b (f b) then weight c w x f else 0

open scoped Classical in
def localMass (P : C → E → Prop) (b : C) :=
  ∑ i, if P b i then entry c w x b i else 0

theorem factor [Fintype C] (P : C → E → Prop) :
    event c w x P = ∏ b, localMass c w x P b := by
  classical
  unfold localMass
  rw [Fintype.prod_sum (fun b i => if P b i then entry c w x b i else 0)]
  exact sum_congr rfl fun f _ => Fintype.prod_ite_zero.symm

def pin (i : E) (b : C) (e : E) : Prop := b = c i → e = i

theorem pin_free {i : E} {b : C} (h : b ≠ c i) :
    localMass c w x (pin c i) b = mass c w x b := by
  simp [localMass, pin, h, row_sum]

theorem pin_fixed (i : E) :
    localMass c w x (pin c i) (c i) = x i * w i := by
  classical
  simp [localMass, pin, entry]

variable [Fintype C]

theorem first_event (i : E) :
    event c w x (pin c i) =
    x i * eval (slot (rows c w univ) i) (Fintype.card C - 1) x := by
  rw [factor, ← mul_prod_erase _ _ (mem_univ (c i)), pin_fixed, ← card_univ, first,
    ite_eq_left (mem_univ _), mul_assoc]
  apply congrArg
  apply congrArg
  exact prod_congr rfl fun _ hb => pin_free c w x (mem_erase.mp hb).1

def both (i j : E) (b : C) (e : E) := pin c i b e ∧ pin c j b e

theorem same_exclusion {i j : E} (he : c i = c j) (hne : i ≠ j) :
    event c w x (both c i j) = 0 := by
  rw [factor]
  apply prod_eq_zero (mem_univ (c i))
  apply sum_eq_zero
  intro e _
  split
  next h => exact (hne ((h.1 rfl).symm.trans (h.2 he))).elim
  rfl

theorem independent {i j : E} (he : c i ≠ c j) :
    event c w x (both c i j) * (∑ f, weight c w x f) =
      event c w x (pin c i) * event c w x (pin c j) := by
  classical
  rw [factor, factor, factor, partition_function, ← card_univ, value,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  by_cases h : b = c i
  · have k : b ≠ c j := h ▸ he
    rw [pin_free c w x k]
    have e (z : E) : both c i j b z ↔ pin c i b z :=
      ⟨And.left, fun h => ⟨h, fun a => (k a).elim⟩⟩
    apply congrArg (· * mass c w x b)
    exact sum_congr rfl fun z _ => if_congr (e z) rfl rfl
  rw [pin_free c w x h]
  have e (z : E) : both c i j b z ↔ pin c j b z :=
    ⟨And.right, fun k => ⟨fun a => (h a).elim, k⟩⟩
  rw [mul_comm]
  apply congrArg (mass c w x b * ·)
  exact sum_congr rfl fun z _ => if_congr (e z) rfl rfl

theorem joint_event {i j : E} (hne : i ≠ j) (hz : 0 < ∑ f, weight c w x f) :
    event c w x (both c i j) =
    x i * x j * eval (slot (slot (rows c w univ) i) j) (Fintype.card C - 2) x := by
  by_cases he : c i = c j
  · rw [same_exclusion c w x he hne, ← card_univ, second]
    simp [he]
  apply mul_right_cancel₀ hz.ne'
  rw [independent c w x he, first_event, first_event, partition_function]
  have h := difference c w x univ i j
  rw [ite_eq_right (fun h => he h.1), card_univ, sub_eq_zero] at h
  rw [mul_assoc (x i * x j), ← h]
  ring

theorem covariance (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) {i j : E}
    (hne : i ≠ j) (hz : 0 < ∑ f, weight c w x f) :
    let Z := ∑ f, weight c w x f
    event c w x (both c i j) / Z -
      (event c w x (pin c i) / Z) * (event c w x (pin c j) / Z) ≤ 0 := by
  dsimp
  rw [joint_event c w x hne hz, first_event, first_event, partition_function]
  rw [partition_function] at hz
  simpa only [card_univ] using factorial_covariance c w x univ hw hx (by simpa using hz) i j

end LorentzianMatroidExpansion.RainbowLaw

namespace LorentzianMatroidExpansion.RainbowLaw
open Finset Capacity
variable {C E V : Type} [Fintype C] [DecidableEq C]
  (c : E → C) (w : Vec E) (edge : E → Finset V)

def Matching (s : Multiset E) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (edge i) (edge j)

open scoped Classical in
def rainbow : Table E := fun s => if Matching edge s then rows c w univ s else 0

/-- Overlap within each color is unrestricted. Only edges of nonzero weight
from different classes must be disjoint. -/
def Separated : Prop :=
  ∀ i j, w i ≠ 0 → w j ≠ 0 → c i ≠ c j → Disjoint (edge i) (edge j)

theorem matching_table (h : Separated c w edge) : rainbow c w edge = rows c w univ := by
  funext s
  unfold rainbow
  split
  · rfl
  next hn =>
    by_contra hz
    obtain ⟨hs,hi,hw⟩ := supported c w (Ne.symm hz)
    apply hn
    intro i ix j jx hij
    exact h i j (hw i ix) (hw j jx)
      (fun e => hij ((Multiset.nodup_map_iff_inj_on hs).mp hi i ix j jx e))

variable [Fintype E]

theorem rainbow_lorentzian [DecidableEq E] (h : Separated c w edge)
    (hw : ∀ i, 0 ≤ w i) (d : ℕ) : Lorentzian d (rainbow c w edge) := by
  rw [matching_table c w edge h]
  exact lorentzian c w hw d

theorem rainbow_product (h : Separated c w edge) (x : Vec E) :
    eval (rainbow c w edge) (Fintype.card C) x = ∏ b, mass c w x b := by
  rw [matching_table c w edge h, ← card_univ, value]

theorem rainbow_lower (h : Separated c w edge) (x : Vec E) (L : Vec C)
    (hp : ∀ b, 0 ≤ L b) (hl : ∀ b, L b ≤ mass c w x b) :
    ∏ b, L b ≤ eval (rainbow c w edge) (Fintype.card C) x := by
  rw [rainbow_product c w edge h]
  exact prod_le_prod₀ (fun b _ => hp b) (fun b _ => hl b)

end LorentzianMatroidExpansion.RainbowLaw
