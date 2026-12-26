import TwistCompatibility.Genus2.Family.HBound

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison

open Module
local notation "𝔹" => ZMod 2

/-- Untwisted local conditions, in the same chart as the twisted ones. -/
def reference : Place → List ℕ
  | .real _ => localRows charts 0 0
  | .dyadic _ => localRows charts 2 0
  | .three _ => localRows charts 3 0
  | .five _ => localRows charts 5 0
  | .eleven _ => localRows charts 11 0
  | .sixtyOne _ => localRows charts 61 0
  | .fresh _ => [1,2,4,8]

def gap (w : Place) := rank (reference w ++ w.L) - w.h

def codim (w : Place) := w.h - finrank 𝔹
  (rowSpace (2*w.h) (reference w) ⊓ allowed w : Submodule 𝔹 (Local w))

theorem reference_check (w : Place) :
    rank (reference w) = w.h ∧ bounded (2*w.h) (reference w) = true := by
  cases w <;> rename_i i <;> revert i <;> decide +kernel

theorem gap_eq (w : Place) : gap w = codim w := by
  obtain ⟨hr,hb⟩ := reference_check w
  have h := checked w
  simp only [Place.checked,Bool.and_eq_true,bounded_spec] at h
  have hl := fun x (hx : x ∈ w.L) => h.1.1.1 x (List.mem_append_right _ hx)
  have hv := bounded_spec.mp hb
  have hu : ∀ x ∈ reference w ++ w.L, x < 2^(2*w.h) :=
    fun x hx => (List.mem_append.mp hx).elim (hv x) (hl x)
  rw [rank_span _ _ hv] at hr
  have hs : rowSpace (2*w.h) (reference w ++ w.L) =
      rowSpace (2*w.h) (reference w) ⊔ allowed w := by
    have he : {x | x ∈ reference w ++ w.L} = {x | x ∈ reference w} ∪ {x | x ∈ w.L} :=
      by ext; simp
    rw [rowSpace,he,Set.image_union,Submodule.span_union]
    rfl
  have hd := (rowSpace (2*w.h) (reference w)).finrank_sup_add_finrank_inf_eq (allowed w)
  rw [hr,(surplus_exact w).2.1] at hd
  rw [gap,rank_span _ _ hu,hs,codim]
  have hh (a b n : ℕ) (ht : a + b = n + n) : a - n = n - b := by omega
  exact hh _ _ _ hd

theorem tables :
    (∀ i : Fin 2, codim (.real i) = 2*i.val) ∧
    (∀ i : Fin 4, codim (.dyadic i) = if i = 0 then 0 else 4) ∧
    (∀ i : Fin 2, codim (.three i) = 2*i.val ∧
      codim (.five ⟨i.val,by omega⟩) = 2*i.val ∧
      codim (.eleven ⟨i.val,by omega⟩) = 0 ∧
      codim (.sixtyOne ⟨i.val,by omega⟩) = 2*i.val) ∧
    ∀ i : Fin 128, codim (.fresh i) = 4 := by
  simp_rw [← gap_eq]
  decide +kernel

def total (d : ℤ) :=
  codim (.real (realIndex d)) + codim (.dyadic (twoIndex d)) +
    codim (.three (symbol 3 d)) + codim (.five (oddIndex 5 d)) +
    codim (.eleven (oddIndex 11 d)) + codim (.sixtyOne (oddIndex 61 d)) +
    ∑ p ∈ d.natAbs.primeFactors, codim (.fresh (freshIndex p d))

def FreshTwist (d : ℤ) : Prop :=
  Squarefree d ∧ ∀ p ∈ 2 :: model.old, ¬ p ∣ d.natAbs

theorem local_sum {d : ℤ} (hd : FreshTwist d) :
    total d = 2 * (realIndex d).val + (if twoIndex d = 0 then 0 else 4) +
      2*(symbol 3 d).val + 2*(symbol 5 d).val + 0 + 2*(symbol 61 d).val +
      d.natAbs.primeFactors.card * 4 := by
  have hi (p : ℕ) (hp : p ∈ 2 :: model.old) :
      oddIndex p d = ⟨(symbol p d).val, by omega⟩ := by
    simp [oddIndex,hd.2 p hp]
  obtain ⟨a,b,c,e⟩ := tables
  simp only [total,hi 5 (by decide),hi 11 (by decide),hi 61 (by decide),
    a,b,(c _).1,(c _).2.1,(c _).2.2.1,(c _).2.2.2,e,Finset.sum_const,smul_eq_mul]

theorem sum_even {d : ℤ} (hd : FreshTwist d) : Even (total d) := by
  rw [Nat.even_iff,local_sum hd]
  split <;> omega

theorem base : sAlg 1 = 2 := by
  rw [squarefree_value (by simp),normalized,ite_eq_left (by decide),signed_units.1]

/-- Apply the Selmer parity comparison to an arbitrary twist with fresh support.
The comparison law is the input from the common quadratic form theorem. -/
theorem even_of_comparison {d : ℤ} (hd : FreshTwist d) {s : ℕ}
    (h : s ≡ sAlg 1 + total d [MOD 2]) : Even s := by
  have he := Nat.even_iff.mp (sum_even hd)
  rw [base,Nat.ModEq] at h
  rw [Nat.even_iff]
  omega

theorem prime_even {d : ℤ} (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: model.old) :
    Even (sAlg d) := by
  rw [new_prime_value hp hn,reduced_eq verified (index_key _).1]
  have h : ∀ k : Fin 64, excess model charts k.val % 2 = 0 := by decide +kernel
  exact Nat.even_iff.mpr (h ⟨_,(index_key _).1⟩)

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
