import AlgebraicLifting.CharTwo.Pivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [Field K]
open AlgebraicLifting.CharTwo.Graph (A pair quadric graphQuadric graphDisjoint)

namespace Net
open Model

def maximum (m : ℕ) := ∑ n ∈ range (m+1), scale n
def threshold (m : ℕ) := 2^(m+1)*(2^m*maximum m)

theorem arithmetic {q n m : ℕ} (hq : 2 ≤ q) (hn : n ≤ m)
    (h : (q-1)^n*(q-1) ≤ 2^n * (maximum m * q^n)) : q ≤ threshold m := by
  have h0 : 0 < q^n := by positivity
  apply le_of_mul_le_mul_right _ h0
  calc
    _ = q^(n+1) := by ring
    _ ≤ (2*(q-1))^(n+1) := Nat.pow_le_pow_left (by omega) _
    _ = 2^(n+1)*((q-1)^n*(q-1)) := by rw [mul_pow,pow_succ (q-1)]
    _ ≤ 2^(n+1)*(2^n*(maximum m*q^n)) := Nat.mul_le_mul_left _ h
    _ ≤ 2^(m+1)*(2^m*(maximum m*q^n)) := by gcongr
    _ = _ := by unfold threshold; ring

variable [CharP K 2] [Fintype K]
theorem acyclic (D : Net ι K) (ha : DAG D.W D.e) {m : ℕ}
    (hn : Fintype.card ι ≤ m) (hb : threshold m < Fintype.card K) :
    ∃ z, D.Good z := by
  classical
  by_contra! h
  have he (z : ι → Kˣ) : ∃ w, D.sol (vals z) w ∧ w ≠ 0 := by
    have hh := h (vals z)
    unfold Good at hh
    push Not at hh
    exact hh
  choose w hw hne using he
  let f := fun p : (ι → Kˣ) × Kˣ => support (w p.1)
  have hbound (S : Finset ι) : Fintype.card {p // f p = S} ≤
      maximum m * Fintype.card K ^ Fintype.card ι := by
    apply (D.supportBound ha w hw hne S).trans
    apply Nat.mul_le_mul_right
    exact single_le_sum (f := scale) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans hn)))
  have hh := AlgebraicLifting.CharTwo.Frequency.countByFibers f _ hbound
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_units,Fintype.card_finset] at hh
  exact (not_lt_of_ge (arithmetic Fintype.one_lt_card hn hh)) hb

theorem selectAux {m : ℕ} (hb : threshold m < Fintype.card K) (n : ℕ) :
    ∀ (α : Type) [Fintype α], Fintype.card α = n → n ≤ m →
      ∀ D : Net α K, ∃ z, D.Good z := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ hn hm D
    by_cases hd : DAG D.W D.e
    · exact D.acyclic hd (hn.le.trans hm) hb
    obtain ⟨S,hne,hlow,p,hp,hz⟩ := D.obstruction hd
    have hlt : Fintype.card (Rest S) < n := by
      change Fintype.card {x // ¬ x ∈ S} < n
      rw [Fintype.card_subtype_compl]
      have hh : 0 < S.card := card_pos.mpr hne
      have hss := S.card_le_univ
      rw [show Fintype.card {x // x ∈ S} = S.card by simp]
      omega
    obtain ⟨z,hg⟩ := ih _ hlt (Rest S) rfl (hlt.le.trans hm) (D.reduced S p)
    exact ⟨_, D.liftReduced S p hlow hp hz z hg⟩

/-- The unconstrained square system is invertible somewhere over every large enough field. -/
theorem select (D : Net ι K) (hb : threshold (Fintype.card ι) < Fintype.card K) :
    ∃ z, D.Good z :=
  selectAux hb _ ι rfl le_rfl D

end Net
end AlgebraicLifting.CharTwo.Directed
