import AlgebraicLifting.CharTwo.FrequencyChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Frequency

open scoped Classical

theorem countByFibers {S T : Type} [Fintype S] [Fintype T] [DecidableEq T] (f : S → T)
    (B : ℕ) (h : ∀ t, Fintype.card {s // f s = t} ≤ B) :
    Fintype.card S ≤ Fintype.card T * B := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

namespace Pencil
variable {n m d r size : ℕ} {K : Type} [Field K] [Fintype K] [CharP K 2] (A : Pencil K n m)

theorem chart_bound {S : Type} [Fintype S] (g : S → Freq K n m) (hg : Function.Injective g)
    (I : Finset (Fin m)) (P : Finset (Fin n))
    (hstr : ∀ s, A.inStratum d r (g s))
    (hchart : ∀ s, I.card = d ∧ P.card = d+r+1 ∧ A.Selected (g s) I ∧
      (A.block I P (g s)).det ≠ 0) :
    Fintype.card S ≤ 2 ^ Fintype.card (Free P) * Fintype.card K ^ (2*d+r+1) := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    obtain ⟨hi, hp, _⟩ := hchart s
    let f : S → (↥I → K) × (↥P → K) := fun z => (fun i => (g z).2 i, fun i => (g z).1 i)
    have hb (y) : Fintype.card {s // f s = y} ≤ 2 ^ Fintype.card (Free P) := by
      refine A.fiber_bound I P (fun z : {s // f s = y} => g z)
        (hg.comp Subtype.val_injective) hi hp (fun z => hstr z)
        (fun z => (hchart z).2.2.1) (fun z => (hchart z).2.2.2) ?_ ?_
      · exact fun a b i => congrFun (congrArg Prod.fst (a.property.trans b.property.symm)) i
      · exact fun a b i => congrFun (congrArg Prod.snd (a.property.trans b.property.symm)) i
    refine (countByFibers f _ hb).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, hi, hp, ← pow_add, show d + (d+r+1) = 2*d+r+1 by omega, mul_comm]

theorem sum_free (n : ℕ) :
    (∑ P : Finset (Fin n), 2 ^ Fintype.card (Free P)) = 3 ^ n := by
  have h := Finset.prod_add (fun _ : Fin n => (1 : ℕ)) (fun _ => 2) Finset.univ
  simp only [Finset.powerset_univ, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h
  simpa only [Free, Fintype.card_coe, Finset.compl_eq_univ_sdiff] using h.symm

theorem stratum_sharp (hn : 0 < n) (d r : ℕ) :
    A.count d r ≤ (2 ^ m * 3 ^ n) * Fintype.card K ^ (2*d+r+1) := by
  let S := {p // A.inStratum d r p}
  let T := Finset (Fin m) × Finset (Fin n)
  have charts (s : S) : ∃ c : T, c.1.card = d ∧ c.2.card = d+r+1 ∧
      A.Selected s.val c.1 ∧ (A.block c.1 c.2 s.val).det ≠ 0 := by
    obtain ⟨I, hi, hsel⟩ := A.selectRows hn s.property
    obtain ⟨P, hp, he⟩ := A.selectPrincipal s.property hi hsel
    exact ⟨(I,P), hi, hp, hsel, he⟩
  choose f hf using charts
  have hb (c : T) : Fintype.card {s // f s = c} ≤ 2 ^ Fintype.card (Free c.2) * Fintype.card K ^ (2*d+r+1) := by
    refine A.chart_bound (fun z : {s // f s = c} => z.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) c.1 c.2 (fun z => z.val.property) ?_
    rintro ⟨s, rfl⟩
    exact hf s
  rw [count, Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv f),
    Fintype.card_sigma]
  refine (Finset.sum_le_sum (s := Finset.univ) fun c _ => hb c).trans_eq ?_
  rw [← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [sum_free, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul]

end Pencil

end AlgebraicLifting.CharTwo.Frequency
