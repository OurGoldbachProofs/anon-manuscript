module
public import LorentzianMatroidExpansion.CapPermanent
public import LorentzianMatroidExpansion.MatroidBases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.RainbowLaw
open Finset hiding diag
open Capacity

/-! The variables are objects of type E. Each object belongs to one class
in C. At degree |B| the table selects exactly one object in each class in B. -/

variable {C E : Type} [DecidableEq C] (c : E → C) (w : Vec E)

open scoped Classical in
def rows (B : Finset C) : Table E := fun s =>
  if (s.map c).Nodup ∧ (∀ b ∈ s.map c, b ∈ B) then (s.map w).prod else 0

theorem slot_rows (B : Finset C) (i : E) :
    slot (rows c w B) i = fun s =>
      (if c i ∈ B then w i else 0) * rows c w (B.erase (c i)) s := by
  funext s
  have h : (∀ b ∈ s.map c, b ∈ B.erase (c i)) ↔
      c i ∉ s.map c ∧ ∀ b ∈ s.map c, b ∈ B := by
    constructor
    · intro h
      exact ⟨fun hi => (mem_erase.mp (h _ hi)).1 rfl, fun b hb => (mem_erase.mp (h b hb)).2⟩
    · rintro ⟨hn, h⟩ b hb
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hb), h b hb⟩
  simp only [slot, rows, Multiset.map_cons, Multiset.prod_cons, Multiset.nodup_cons,
    Multiset.forall_mem_cons, h]
  split_ifs <;> first | ring1 | tauto

variable [Fintype C]

theorem rows_pull :
    rows c w univ = pull (fun i => w i • point (c i)) distinctTable := by
  funext s
  rw [pull_coordinates]
  simp [rows, distinctTable]

theorem lorentzian [Fintype E] [DecidableEq E] (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    Lorentzian d (rows c w univ) := by
  rw [rows_pull]
  exact (distinct_lorentzian d).specialize c w hw

theorem supported {s : Multiset E} (hs : rows c w univ s ≠ 0) :
    s.Nodup ∧ (s.map c).Nodup ∧ ∀ i ∈ s, w i ≠ 0 := by
  unfold rows at hs
  split at hs
  next h =>
    exact ⟨Multiset.Nodup.of_map c h.1, h.1, fun i hi hz =>
      hs (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i,hi,hz⟩))⟩
  exact (hs rfl).elim

theorem all_colors {s : Multiset E} (hs : rows c w univ s ≠ 0)
    (hn : s.card = Fintype.card C) (b : C) : ∃ i ∈ s, c i = b := by
  have he : (s.map c).toFinset = univ :=
    eq_univ_of_card _ (by rw [Multiset.toFinset_card_of_nodup (supported c w hs).2.1,
      Multiset.card_map, hn])
  exact Multiset.mem_map.mp (Multiset.mem_toFinset.mp (he.symm ▸ mem_univ b))

end LorentzianMatroidExpansion.RainbowLaw

namespace LorentzianMatroidExpansion.RainbowLaw
open Finset hiding diag
open Capacity

variable {C E : Type} [Fintype E]

theorem mix_scale (p : Table E) (a : ℝ) (vs : List (Vec E)) (s : Multiset E) :
    mix (fun t => a * p t) vs s = a * mix p vs s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    simp only [mix_cons, deriv, ih, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem diag_step (p : Table E) (x : Vec E) (n : ℕ) :
    diag p (n+1) x = ∑ i, x i * diag (slot p i) n x := by
  simp only [diag, List.replicate_succ, mix_cons, deriv, mix_slot, slot]

variable [DecidableEq C] (c : E → C) (w x : Vec E)

def mass (b : C) := ∑ i with c i = b, x i * w i

theorem diag_rows (B : Finset C) (n : ℕ) (hn : B.card = n) :
    diag (rows c w B) n x = (n.factorial : ℝ) * ∏ b ∈ B, mass c w x b := by
  induction n generalizing B with
  | zero =>
    rw [card_eq_zero.mp hn]
    simp [diag, mix_nil, rows]
  | succ n ih =>
    rw [diag_step]
    have h : ∀ i, x i * diag (slot (rows c w B) i) n x =
        if c i ∈ B then x i * w i *
          (n.factorial * ∏ b ∈ B.erase (c i), mass c w x b) else 0 := by
      intro i
      rw [slot_rows, diag, mix_scale, ← diag]
      by_cases hi : c i ∈ B
      · rw [ite_eq_left hi, ite_eq_left hi, ih _ (by rw [card_erase_of_mem hi, hn]; omega)]
        ring
      simp [hi]
    simp only [h]
    rw [← sum_filter, ← sum_fiberwise_of_maps_to
      (s := univ.filter (fun i => c i ∈ B)) (t := B) (g := c)
      (fun _ h => (mem_filter.mp h).2)]
    calc
      _ = ∑ _b ∈ B, (n.factorial : ℝ) * ∏ b ∈ B, mass c w x b := by
        apply sum_congr rfl
        intro b hb
        have hf : ((univ.filter fun i => c i ∈ B).filter fun i => c i = b) =
            univ.filter fun i => c i = b := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨h.symm ▸ hb, h⟩⟩
        rw [hf, ← mul_prod_erase B _ hb, mul_left_comm, show mass c w x b = ∑ i with c i = b, x i * w i from rfl, sum_mul]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hn, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

theorem value (B : Finset C) :
    eval (rows c w B) B.card x = ∏ b ∈ B, mass c w x b := by
  rw [eval, diag_rows c w x B _ rfl, mul_div_cancel_left₀ _ (by positivity)]

end LorentzianMatroidExpansion.RainbowLaw
