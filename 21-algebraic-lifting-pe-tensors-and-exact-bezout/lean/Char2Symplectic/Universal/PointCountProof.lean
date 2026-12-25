import Char2Symplectic.Universal.FrequencyChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Universal.Frequency

open scoped Classical

theorem countByFibers {S T : Type} [Fintype S] [Fintype T] [DecidableEq T] (f : S → T)
    (B : ℕ) (h : ∀ t, Fintype.card {s // f s = t} ≤ B) :
    Fintype.card S ≤ Fintype.card T * B := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

namespace Pencil
variable {n m d r size : ℕ} {K : Type} [Field K] [Fintype K] [CharP K 2] (A : Pencil K n m)

def chartCost (size : ℕ) := (2 * size + 4) ^ size

theorem cost_le (I : Finset (Fin m)) (P : Finset (Fin n)) (hs : n + m ≤ size) :
    (1 + 2 * Fintype.card (Indices I P) + 1) ^ Fintype.card (Free P) ≤ chartCost size := by
  have hm : I.card ≤ m := by simpa using I.card_le_univ
  have hn : P.card ≤ n := by simpa using P.card_le_univ
  have hc : Pᶜ.card ≤ n := by simpa using Pᶜ.card_le_univ
  simp only [Indices, Free, Fintype.card_sum, Fintype.card_option, Fintype.card_coe, chartCost]
  exact (Nat.pow_le_pow_left (by omega : 1+2*(P.card+(I.card+1))+1 ≤ 2*size+4) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem chart_bound {S : Type} [Fintype S] (g : S → Freq K n m) (hg : Function.Injective g)
    (I : Finset (Fin m)) (P : Finset (Fin n)) (hs : n + m ≤ size)
    (hstr : ∀ s, A.inStratum d r (g s))
    (hchart : ∀ s, I.card = d ∧ P.card = d+r+1 ∧ A.Selected (g s) I ∧
      (A.block I P (g s)).det ≠ 0) :
    Fintype.card S ≤ chartCost size * Fintype.card K ^ (2*d+r+1) := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    obtain ⟨hi, hp, _⟩ := hchart s
    let f : S → (↥I → K) × (↥P → K) := fun z => (fun i => (g z).2 i, fun i => (g z).1 i)
    have hb (y) : Fintype.card {s // f s = y} ≤ chartCost size := by
      refine le_trans ?_ (cost_le I P hs)
      refine A.fiber_bound I P (fun z : {s // f s = y} => g z)
        (hg.comp Subtype.val_injective) hi hp (fun z => hstr z)
        (fun z => (hchart z).2.2.1) (fun z => (hchart z).2.2.2) ?_ ?_
      · exact fun a b i => congrFun (congrArg Prod.fst (a.property.trans b.property.symm)) i
      · exact fun a b i => congrFun (congrArg Prod.snd (a.property.trans b.property.symm)) i
    refine (countByFibers f _ hb).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, hi, hp, ← pow_add, show d + (d+r+1) = 2*d+r+1 by omega, mul_comm]

theorem stratum_bound (hn : 0 < n) (hs : n + m ≤ size) (d r : ℕ) :
    A.count d r ≤ (2 ^ size * chartCost size) * Fintype.card K ^ (2*d+r+1) := by
  let S := {p // A.inStratum d r p}
  let T := Finset (Fin m) × Finset (Fin n)
  have charts (s : S) : ∃ c : T, c.1.card = d ∧ c.2.card = d+r+1 ∧
      A.Selected s.val c.1 ∧ (A.block c.1 c.2 s.val).det ≠ 0 := by
    obtain ⟨I, hi, hsel⟩ := A.selectRows hn s.property
    obtain ⟨P, hp, he⟩ := A.selectPrincipal s.property hi hsel
    exact ⟨(I,P), hi, hp, hsel, he⟩
  choose f hf using charts
  have hb (c : T) : Fintype.card {s // f s = c} ≤ chartCost size * Fintype.card K ^ (2*d+r+1) := by
    refine A.chart_bound (fun z : {s // f s = c} => z.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) c.1 c.2 hs (fun z => z.val.property) ?_
    rintro ⟨s, rfl⟩
    exact hf s
  rw [count, Nat.card_eq_fintype_card, mul_assoc]
  refine (countByFibers f _ hb).trans ?_
  apply Nat.mul_le_mul_right
  simp only [T, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Pencil

/-- The constant is independent of the finite field and of all pencil entries. -/
theorem uniformPointCount_proved : Universal.Frequency.UniformPointCount := by
  intro size
  refine ⟨2 ^ size * Pencil.chartCost size, ?_⟩
  intro K hK hf hc n m hn hs A d r _
  exact A.stratum_bound hn hs d r

#print axioms Pencil.stratum_bound
#print axioms uniformPointCount_proved

end Char2Symplectic.Universal.Frequency
