import CernySynchronizingAndSpectralDescentSystems.CsaCore
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {Q L : Type}

def orbit (A : DFA Q L) (v : Q → ℚ) (k : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {f | ∃ w, List.length w ≤ k ∧ f = v ∘ act A w}

theorem orbit_word {A : DFA Q L} {v : Q → ℚ} {k : ℕ} {w : List L}
    (h : w.length ≤ k) : v ∘ act A w ∈ orbit A v k :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem orbit_step (A : DFA Q L) (v : Q → ℚ) (k : ℕ) :
    orbit A v k ≤ orbit A v (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact orbit_word (hw.trans (Nat.le_succ k))

theorem orbit_pull {A : DFA Q L} {v f : Q → ℚ} {k : ℕ}
    (h : f ∈ orbit A v k) (a : L) : f ∘ A.step a ∈ orbit A v (k+1) := by
  unfold orbit at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact orbit_word (w := a :: w) (Nat.succ_le_succ hw)
  | zero => exact (orbit A v (k+1)).zero_mem
  | add x y _ _ ih jh => exact (orbit A v (k+1)).add_mem ih jh
  | smul a x _ ih => exact (orbit A v (k+1)).smul_mem a ih

theorem orbit_stable {A : DFA Q L} {v : Q → ℚ} {k : ℕ}
    (h : orbit A v k = orbit A v (k+1)) (u : List L) :
    v ∘ act A u ∈ orbit A v k := by
  induction u with
  | nil => exact orbit_word (Nat.zero_le _)
  | cons a u ih =>
    rw [h]
    exact orbit_pull ih a

variable [Fintype Q]

theorem orbit_zero {A : DFA Q L} {v : Q → ℚ} {k : ℕ}
    (h : ∀ w, List.length w ≤ k → ∑ x, v (act A w x) = 0)
    {f : Q → ℚ} (hf : f ∈ orbit A v k) : ∑ x, f x = 0 := by
  unfold orbit at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact h w hw
  | zero => simp
  | add x y _ _ ih jh => simp only [Pi.add_apply, Finset.sum_add_distrib, ih, jh, add_zero]
  | smul a x _ ih => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ih, mul_zero]

theorem short_escape (A : DFA Q L) (v : Q → ℚ) (u : List L)
    (hu : ∑ x, v (act A u x) ≠ 0) :
    ∃ w, w.length ≤ Fintype.card Q - 1 ∧ ∑ x, v (act A w x) ≠ 0 := by
  by_contra hc
  have hz (k : ℕ) (hk : k ≤ Fintype.card Q - 1) (w : List L) (hw : w.length ≤ k) :
      ∑ x, v (act A w x) = 0 := by
    by_contra hn
    exact hc ⟨w,hw.trans hk,hn⟩
  have outside (k : ℕ) (hk : k ≤ Fintype.card Q - 1) :
      v ∘ act A u ∉ orbit A v k := fun h => hu (orbit_zero (hz k hk) h)
  have hd (k : ℕ) (hk : k ≤ Fintype.card Q - 1) :
      k < Module.finrank ℚ (orbit A v k) := by
    induction k with
    | zero =>
      have hn : v ≠ 0 := by
        intro he
        subst v
        simp at hu
      have hne : (⊥ : Submodule ℚ (Q → ℚ)) ≠ orbit A v 0 := by
        intro he
        have hm : v ∈ orbit A v 0 := orbit_word (w := []) (Nat.le_refl 0)
        rw [← he, Submodule.mem_bot] at hm
        exact hn hm
      exact Nat.lt_of_le_of_lt (Nat.zero_le _)
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne bot_le hne))
    | succ k ih =>
      have hk' : k ≤ Fintype.card Q - 1 := by omega
      have hne : orbit A v k ≠ orbit A v (k+1) :=
        fun he => outside k hk' (orbit_stable he u)
      exact lt_of_le_of_lt (ih hk')
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (orbit_step A v k) hne))
  have hn : orbit A v (Fintype.card Q - 1) ≠ ⊤ := by
    intro ht
    apply outside _ (le_refl _)
    rw [ht]
    exact Submodule.mem_top
  have hi := Submodule.finrank_lt hn
  rw [Module.finrank_pi] at hi
  have hlo := hd _ (le_refl _)
  omega

variable [DecidableEq Q]

def contrast (S : Finset Q) (x : Q) : ℚ :=
  (Fintype.card Q : ℚ) * (if x ∈ S then 1 else 0) - S.card

theorem contrast_zero (A : DFA Q L) (S : Finset Q) (w : List L)
    (hn : 0 < Fintype.card Q) :
    (∑ x, contrast S (act A w x)) = 0 ↔ (pre A w S).card = S.card := by
  have hn' : (Fintype.card Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [contrast, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_eq_zero, mul_right_inj' hn',
    Nat.cast_inj, pre]

theorem short_change {A : DFA Q L} (h : IsSynchronizing A) (S : Finset Q)
    (hs : 0 < S.card) (hlt : S.card < Fintype.card Q) :
    ∃ w, w.length ≤ Fintype.card Q - 1 ∧ (pre A w S).card ≠ S.card := by
  obtain ⟨u,q,hu⟩ := h
  have hn := hs.trans hlt
  have hne : (pre A u S).card ≠ S.card := by
    by_cases hq : q ∈ S
    · simpa [pre, hu, hq] using hlt.ne'
    · simpa [pre, hu, hq] using hs.ne
  obtain ⟨w,hw,hv⟩ := short_escape A (contrast S) u (mt (contrast_zero A S u hn).mp hne)
  exact ⟨w,hw,mt (contrast_zero A S w hn).mpr hv⟩

end CernySynchronizingAndSpectralDescentSystems
