import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Elimination
open Matrix Module Finset
open scoped Classical

variable {K X I J A B : Type} [Field K] [Fintype A] [Fintype I] [Fintype J] [Fintype B]
  {r : ℕ}

/-- If the compressed submatrix already has full available rank, all
columns are determined by their projections onto its rows. -/
theorem recover (M : Matrix I J K) (N : Matrix I B K) (ρ : A → I)
    (hc : ∀ b, ∃ j, M.col j = N.col b)
    (hr : M.rank ≤ (N.submatrix ρ id).rank) :
    (∀ j, M.col j ∈ Submodule.span K (Set.range N.col)) ∧
    Function.Injective ((LinearMap.funLeft K K ρ).domRestrict
      (Submodule.span K (Set.range N.col))) := by
  let U := Submodule.span K (Set.range N.col)
  let V := Submodule.span K (Set.range M.col)
  let f := LinearMap.funLeft K K ρ
  have huv : U ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨b,rfl⟩
    exact hc b
  have hf : finrank K V ≤ finrank K (f.domRestrict U).range := by
    rw [LinearMap.range_domRestrict]
    unfold U
    rw [Submodule.map_span]
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols] at hr
    refine hr.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨b,rfl⟩
    exact ⟨N.col b,⟨b,rfl⟩,rfl⟩
  have hdim := (f.domRestrict U).finrank_range_add_finrank_ker
  have hu := Submodule.finrank_mono huv
  have e : U = V := Submodule.eq_of_le_of_finrank_le huv (by omega)
  constructor
  · intro j
    change M.col j ∈ U
    rw [e]
    exact Submodule.subset_span ⟨j,rfl⟩
  · have hz : finrank K (f.domRestrict U).ker = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

theorem unique_lift (M : K → Matrix I J K) (ρ : A → I) (σ : B → J)
    (i : I) (j : J) (hd : Function.Injective (fun x => M x i j))
    (hc : ∀ x b, (M x).col (σ b) = (M 0).col (σ b))
    (hp : ∀ x a, M x (ρ a) j = M 0 (ρ a) j)
    (hr : r ≤ ((M 0).submatrix ρ σ).rank) {x y : K}
    (hx : (M x).rank ≤ r) (hy : (M y).rank ≤ r) : x = y := by
  let N := (M 0).submatrix id σ
  have recov (t : K) (ht : (M t).rank ≤ r) :=
    recover (M t) N ρ (fun b => ⟨σ b,hc t b⟩) (ht.trans hr)
  let U := Submodule.span K (Set.range N.col)
  let u : U := ⟨(M x).col j,(recov x hx).1 j⟩
  let v : U := ⟨(M y).col j,(recov y hy).1 j⟩
  have e : u = v := (recov x hx).2 (funext fun a => (hp x a).trans (hp y a).symm)
  exact hd (congrArg (fun z : U => z.val i) e)

variable [Fintype K] [Fintype X]

/-- An arbitrary rank-one direction, in bases with one distinguished
entry. Only the fixed columns and the distinguished column are used. -/
theorem recurrence (M : X → K → Matrix I J K) (ρ : A → I) (σ : B → J)
    (i : I) (j : J) (hd : ∀ t, Function.Injective (fun x => M t x i j))
    (hc : ∀ t x b, (M t x).col (σ b) = (M t 0).col (σ b))
    (hp : ∀ t x a, M t x (ρ a) j = M t 0 (ρ a) j) (r : ℕ) :
    Nat.card {z : X × K // (M z.1 z.2).rank ≤ r+1} ≤
      Nat.card {t // ((M t 0).submatrix ρ σ).rank ≤ r+1} +
      (Fintype.card K - 1) * Nat.card {t // ((M t 0).submatrix ρ σ).rank ≤ r} := by
  let s := fun t => ((M t 0).submatrix ρ σ).rank
  let h := fun t x => (M t x).rank ≤ r+1
  have H (t) : Fintype.card {x // h t x} ≤
      (if s t ≤ r+1 then 1 else 0) + (Fintype.card K - 1) * (if s t ≤ r then 1 else 0) := by
    by_cases hr : s t ≤ r
    · rw [ite_eq_left (hr.trans (Nat.le_succ _)), ite_eq_left hr, mul_one]
      have hq : 0 < Fintype.card K := Fintype.card_pos
      exact (Fintype.card_subtype_le (h t)).trans (by omega)
    rw [ite_eq_right hr, mul_zero, add_zero]
    split
    · apply Fintype.card_le_one_iff.mpr
      exact fun a b => Subtype.ext (unique_lift (M t) ρ σ i j (hd t) (hc t) (hp t)
        (Nat.lt_of_not_ge hr) a.property b.property)
    · rename_i hgt
      refine le_of_eq (Fintype.card_eq_zero_iff.mpr ⟨fun a => hgt ?_⟩)
      have he : (M t a.val).submatrix ρ σ = (M t 0).submatrix ρ σ := by
        ext k l
        exact congrFun (hc t a.val l) (ρ k)
      unfold s
      rw [← he]
      exact ((M t a.val).rank_submatrix_le ρ σ).trans a.property
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype h), Fintype.card_sigma]
  have hs := sum_le_sum (s := univ) fun t _ => H t
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, Fintype.card_subtype, s, h]
    using hs

end TensorRigidity.Elimination
