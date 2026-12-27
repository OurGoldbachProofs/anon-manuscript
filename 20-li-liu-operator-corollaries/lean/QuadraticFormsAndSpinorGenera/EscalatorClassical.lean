import QuadraticFormsAndSpinorGenera.Escalator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Escalator

/-- Positive diagonal integer Gram matrices. -/
def D (a b c d : ℕ) (x y z w : ℤ) : ℤ :=
  a*x^2+b*y^2+c*z^2+d*w^2

def DiagonalRep (a b c d n : ℕ) : Prop := ∃ x y z w : ℤ, D a b c d x y z w = n

def Sharp (a b c d k : ℕ) : Prop :=
  (∀ x y z w, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 → 0 < D a b c d x y z w) ∧
  ∀ n : ℕ, n ≤ 15 → (DiagonalRep a b c d n ↔ n ≠ k)

def evalNat (a b c d : ℕ) (x y z w : Fin 4) : ℕ :=
  a*x.val^2+b*y.val^2+c*z.val^2+d*w.val^2

def check (a b c d k : ℕ) : Bool :=
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    ∀ n : Fin 16, (∃ x y z w, evalNat a b c d x y z w = n.val) ↔ n.val ≠ k)

theorem lower_bound (a : ℕ) (ha : 0 < a) (x : ℤ) : x^2 ≤ (a:ℤ)*x^2 := by
  have h : 1 ≤ (a:ℤ) := by omega
  exact le_mul_of_one_le_left (sq_nonneg x) h

theorem check_sound (a b c d k : ℕ) (h : check a b c d k = true) : Sharp a b c d k := by
  unfold check at h
  obtain ⟨ha,hb,hc,hd,hh⟩ := of_decide_eq_true h
  have hsum (x y z w : ℤ) : x^2+y^2+z^2+w^2 ≤ D a b c d x y z w := by
    unfold D
    linarith [lower_bound a ha x,lower_bound b hb y,lower_bound c hc z,lower_bound d hd w]
  constructor
  · intro x y z w h
    by_contra! hn
    have hu := (hsum x y z w).trans hn
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    have hw := sq_nonneg w
    rcases h with h|h|h|h <;> exact h (sq_eq_zero_iff.mp (by linarith))
  · intro n hn
    rw [← show (∃ x y z w, evalNat a b c d x y z w = n) ↔ n ≠ k from hh ⟨n,by omega⟩]
    constructor
    · rintro ⟨x,y,z,w,he⟩
      have hu := hsum x y z w
      rw [he] at hu
      have hx := sq_nonneg x
      have hy := sq_nonneg y
      have hz := sq_nonneg z
      have hw := sq_nonneg w
      have hn' : (n:ℤ) < 16 := by omega
      refine ⟨⟨x.natAbs,abs_bound (by norm_num; linarith)⟩,
        ⟨y.natAbs,abs_bound (by norm_num; linarith)⟩,
        ⟨z.natAbs,abs_bound (by norm_num; linarith)⟩,
        ⟨w.natAbs,abs_bound (by norm_num; linarith)⟩,?_⟩
      apply Int.ofNat_inj.mp
      unfold evalNat
      push_cast
      simpa only [D, sq_abs] using he
    · rintro ⟨x,y,z,w,he⟩
      refine ⟨x.val,y.val,z.val,w.val,?_⟩
      unfold D
      unfold evalNat at he
      exact_mod_cast he

theorem sharp1 : Sharp 2 2 2 3 1 :=
  check_sound 2 2 2 3 1 (by decide +kernel)

theorem sharp2 : Sharp 1 3 3 4 2 :=
  check_sound 1 3 3 4 2 (by decide +kernel)

theorem sharp3 : Sharp 1 1 4 5 3 :=
  check_sound 1 1 4 5 3 (by decide +kernel)

theorem sharp5 : Sharp 1 2 6 6 5 :=
  check_sound 1 2 6 6 5 (by decide +kernel)

theorem sharp6 : Sharp 1 1 3 7 6 :=
  check_sound 1 1 3 7 6 (by decide +kernel)

theorem sharp7 : Sharp 1 1 1 9 7 :=
  check_sound 1 1 1 9 7 (by decide +kernel)

theorem sharp10 : Sharp 1 2 3 11 10 :=
  check_sound 1 2 3 11 10 (by decide +kernel)

theorem sharp14 : Sharp 1 1 2 15 14 :=
  check_sound 1 1 2 15 14 (by decide +kernel)

theorem sharp15 : Sharp 1 2 5 5 15 :=
  check_sound 1 2 5 5 15 (by decide +kernel)

theorem truant15 : (∀ n, 1 ≤ n → n < 15 → DiagonalRep 1 2 5 5 n) ∧
    ¬ DiagonalRep 1 2 5 5 15 :=
  ⟨fun n _ hn ↦ (sharp15.2 n hn.le).mpr hn.ne,
    fun he ↦ (sharp15.2 15 le_rfl).mp he rfl⟩

end Escalator
end QuadraticFormsAndSpinorGenera
