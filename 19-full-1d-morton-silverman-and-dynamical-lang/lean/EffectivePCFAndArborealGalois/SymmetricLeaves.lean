import Mathlib
import EffectivePCFAndArborealGalois.SymmetricRootLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.SymmetricLeaves

export EffectivePCFAndArborealGalois.SymmetricRootLaw (root_average)
export EffectivePCFAndArborealGalois.BranchingLaws (symmetric sequence symmetric_rate)

variable {d : ℕ}

noncomputable def fraction {G : Type} (P : G → Prop) : ℝ :=
  (Nat.card {g : G // P g} : ℝ) / Nat.card G

def hit {G : Type} (P : G → Prop) (w : Equiv.Perm (Fin d) × (Fin d → G)) : Prop :=
  ∃ i, w.1 i = i ∧ P (w.2 i)

theorem complement {G : Type} [Fintype G] [Nonempty G] (P : G → Prop)
    [DecidablePred P] :
    (∑ g, if ¬P g then (1:ℝ) else 0) = Fintype.card G * (1 - fraction P) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, Fintype.card_subtype_compl]
  have he : Fintype.card {g : G // P g} ≤ Fintype.card G := Fintype.card_subtype_le _
  have ht : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Nat.cast_sub he, fraction, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  field_simp

theorem one_step (d : ℕ) {G : Type} [Finite G] [Nonempty G] (P : G → Prop) :
    fraction (hit (d := d) P) = symmetric d (fraction P) := by
  classical
  let := Fintype.ofFinite G
  let miss (g : Equiv.Perm (Fin d)) (i : Fin d) (u : G) : ℝ :=
    if g i = i → ¬P u then 1 else 0
  have e (g : Equiv.Perm (Fin d)) (u : Fin d → G) :
      (if ¬hit P (g,u) then (1:ℝ) else 0) = ∏ i, miss g i (u i) := by
    simp [miss, Finset.prod_boole, hit]
  have h (g : Equiv.Perm (Fin d)) (i : Fin d) :
      (∑ u, miss g i u) = Fintype.card G * (if g i = i then 1-fraction P else 1) := by
    by_cases hg : g i = i
    · simpa [miss, hg] using complement P
    · simp [miss, hg]
  have hc := complement (hit (d := d) P)
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow] at hc
  have hf (g : Equiv.Perm (Fin d)) :
      (∑ u, if ¬hit P (g,u) then (1:ℝ) else 0) =
      Fintype.card G ^ d * ∏ i, if g i = i then 1 - fraction P else 1 := by
    simp_rw [e]
    rw [← Fintype.prod_sum (miss g)]
    simp_rw [h]
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [hf] at hc
  rw [← Finset.mul_sum, mul_comm (Fintype.card (Equiv.Perm (Fin d)) : ℝ), mul_assoc] at hc
  have ht : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hp : (0:ℝ) < Fintype.card (Equiv.Perm (Fin d)) := by exact_mod_cast Fintype.card_pos
  rw [← root_average, mul_left_cancel₀ (pow_ne_zero d ht.ne') hc,
    mul_div_cancel_left₀ _ hp.ne']
  ring

def Shape (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Equiv.Perm (Fin d) × (Fin d → Shape d n)

def Word (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Fin d × Word d n

def act (d : ℕ) : (n : ℕ) → Shape d n → Word d n → Word d n
  | 0, _, _ => ()
  | n+1, w, v =>
    let g : Equiv.Perm (Fin d) × (Fin d → Shape d n) := w
    let t : Fin d × Word d n := v
    (g.1 t.1, act d n (g.2 t.1) t.2)

instance (n : ℕ) : Finite (Shape d n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih => rw [Shape]; infer_instance

instance (n : ℕ) : Nonempty (Shape d n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih =>
    obtain ⟨u⟩ := ih
    exact ⟨(1,fun _ => u)⟩

def fixes (d n : ℕ) (g : Shape d n) := ∃ v, act d n g v = v

theorem identity (d n : ℕ) : fraction (fixes d n) = sequence (symmetric d) n := by
  induction n with
  | zero =>
    change fraction (fun _ : Unit => ∃ v : Unit, () = v) = 1
    simp [fraction]
  | succ n ih =>
    rw [sequence, Function.iterate_succ_apply', ← sequence, ← ih, ← one_step]
    change fraction (fun w : Equiv.Perm (Fin d) × (Fin d → Shape d n) =>
      ∃ v : Fin d × Word d n, (w.1 v.1, act d n (w.2 v.1) v.2) = v) = _
    congr 1
    funext w
    simp [hit, fixes, Prod.exists]

theorem bounds (hd : 2 ≤ d) (n : ℕ) :
    1 / ((n:ℝ)+1) ≤ fraction (fixes d n) ∧ fraction (fixes d n) ≤ 3 / ((n:ℝ)+3) := by
  rw [identity]
  exact symmetric_rate hd n

end EffectivePCFAndArborealGalois.SymmetricLeaves

#print axioms EffectivePCFAndArborealGalois.SymmetricLeaves.complement
#print axioms EffectivePCFAndArborealGalois.SymmetricLeaves.one_step
#print axioms EffectivePCFAndArborealGalois.SymmetricLeaves.identity
#print axioms EffectivePCFAndArborealGalois.SymmetricLeaves.bounds
