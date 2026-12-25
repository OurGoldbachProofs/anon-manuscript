import CondensedAnalytic.LiquidTheory.NuclearProduct

/-! Counting signs which disagree at a prescribed number of sites
with each member of a finite family. All estimates are finite. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Rigidity
variable {n k e L : ℕ}
variable {I C : Type} [Fintype I] [Fintype C]

def errors (x y : I → Bool) : Finset I := univ.filter (fun i => x i ≠ y i)

def correct (x : I → Bool) (a : Fin e → Option I) : I → Bool :=
  fun i => if ∃ j, a j = some i then !(x i) else x i

lemma correctable {x y : I → Bool} (h : (errors x y).card ≤ e) :
    ∃ a : Fin e → Option I, correct x a = y := by
  let b : ↥(errors x y) ↪ Fin e :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using h))
  let a := Function.extend b (fun i => some i.val) (fun _ => none)
  have he (i : I) : (∃ j, a j = some i) ↔ x i ≠ y i := by
    constructor
    · rintro ⟨j,hj⟩
      by_cases hj' : j ∈ Set.range b
      · obtain ⟨t,rfl⟩ := hj'
        have hv : some t.val = some i := (b.injective.extend_apply _ _ t).symm.trans hj
        rw [← Option.some.inj hv]
        exact (mem_filter.mp t.property).2
      have hv : a j = none := Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hj')
      rw [hv] at hj
      contradiction
    intro hi
    let t : ↥(errors x y) := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨b t,b.injective.extend_apply _ _ t⟩
  refine ⟨a,funext fun i => ?_⟩
  simp only [correct,he]
  cases x i <;> cases y i <;> decide

omit [Fintype C] in
lemma sum_error_lower (x y : I → Bool) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i, x i ≠ y i → 1 ≤ 2 * f i) :
    ((errors x y).card : ℝ) ≤ 2 * ∑ i, f i := by
  have h := card_nsmul_le_sum (errors x y) (fun i => 2 * f i) (1 : ℝ)
    (fun i hi => he i (mem_filter.mp hi).2)
  rw [nsmul_eq_mul,mul_one] at h
  rw [mul_sum]
  exact h.trans (sum_le_univ_sum_of_nonneg fun i => mul_nonneg (by norm_num) (hf i))

theorem missing (a : C → I → Bool)
    (h : Fintype.card C * (Fintype.card I + 1)^e < 2^Fintype.card I) :
    ∃ y : I → Bool, ∀ c, e < (errors (a c) y).card := by
  let f : C × (Fin e → Option I) → I → Bool := fun u => correct (a u.1) u.2
  by_contra! he
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨c,hc⟩ := he y
    obtain ⟨b,hb⟩ := correctable hc
    exact ⟨(c,b),hb⟩
  have hh := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin] at hh
  exact h.not_ge hh

end CondensedAnalytic.LiquidTheory.Rigidity
