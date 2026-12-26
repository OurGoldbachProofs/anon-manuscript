import GraphMatroidZenithCore.LatinSimple
import GraphMatroidZenithCore.LatinSingleton

/-! A pair meeting a prescribed moving column block in fixed rows.
An ordinary row of degree different from p contributes a binomial factor.
For each color at most one other row can meet that block, and its cofactor
then vanishes modulo p. -/

namespace GraphMatroidZenith
open Finset

variable {p k m q : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

theorem latinMinor_charge (hp : 5 ≤ p) {g : LongRot p k} {D : LatinBoard I}
    (hD : LatinFixed g D) (hs : ∀ e, D e ≤ 1) {a v : I}
    (ha : latinMove m g.1 a = a) (hv : latinMove m g.2 v = v)
    (hn : (latinMatrix ℤ D).adjugate v a ≠ 0) {b : Fin k} (hb : g.2 b ≠ 0)
    {S : Finset I} (hS : ∀ i ∈ S, latinMove m g.1 i = i)
    (hu : a ∉ S) (hd : ∀ i ∈ S, latinDeg D i = p) :
    (p : ℤ)^(∑ i ∈ S, D (i,Sum.inl (b,0))) ∣ (latinMatrix ℤ D).adjugate v a := by
  by_cases h : ∀ i ∈ S, D (i,Sum.inl (b,0)) = 0
  · rw [sum_eq_zero h,pow_zero]
    exact one_dvd _
  have hle := latinBlock_budget hb hS hD hd (latinMinor_distinct hn hu) hs
  apply dvd_trans (pow_dvd_pow _ hle)
  rw [pow_one]
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  apply latinCofactor_cycle hp _ ha hv
  · refine ⟨i,ne_of_mem_of_not_mem hi hu,hS i hi,?_⟩
    rintro (⟨c,j⟩|j) hj
    · have hbc : b ≠ c := by
        intro hbc
        subst c
        simp [latinMove,hb] at hj
      simp [latinMatrix,latinBlock_saturate hD (hS i hi) hb he (hd i hi),latinBlock,hbc]
    · simp [latinMatrix,latinBlock_saturate hD (hS i hi) hb he (hd i hi),latinBlock]
  · intro i j
    simp [latinMatrix,hD i j]

theorem latinSwitched_charge (hp : 5 ≤ p) (hc : Fintype.card I = 2*p+q)
    {g : LongRot p k} {x : LatinTriple I} (hx : x ∈ latinAll I)
    (hr : LatinRegular q x.2.2)
    (hA : LatinFixed g x.1) (hB : LatinFixed g x.2.1)
    {a u v : I} (ha : latinMove m g.1 a = a)
    (hu : latinMove m g.2 u = u) (hv : latinMove m g.2 v = v)
    {b : Fin k} (hb : g.2 b ≠ 0) :
    (p : ℤ)^latinCharge a g b (x.1+x.2.1) ∣ latinSwitched p a u v x := by
  by_cases hn : latinSwitched p a u v x = 0
  · simp [hn]
  let S := (latinRowsStill m g.1).erase a
  let L := S.filter (fun i => latinDeg x.1 i = p)
  let H := S.filter (fun i => ¬latinDeg x.1 i = p)
  let w : I := Sum.inl (b,0)
  have hl (i : I) (hi : i ∈ L) : latinMove m g.1 i = i :=
    (mem_filter.mp (mem_erase.mp (mem_filter.mp hi).1).2).2
  have h₀ : a ∉ L := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have h₁ (i : I) (hi : i ∈ L) : latinDeg x.1 i = p := (mem_filter.mp hi).2
  have h₂ (i : I) (hi : i ∈ L) : latinDeg x.2.1 i = p := by
    have he := (latinDegrees_pair hc hx hr i).1
    rw [h₁ i hi] at he
    omega
  have hs := latinTriple_small ((latinAll_mem _).mp hx)
  have hn' : (latinMatrix ℤ x.1).adjugate v a * (latinMatrix ℤ x.2.1).adjugate u a ≠ 0 :=
    left_ne_zero_of_mul hn
  have hA' := latinMinor_charge hp hA (fun e => by specialize hs e; omega) ha hv
    (left_ne_zero_of_mul hn') hb hl h₀ h₁
  have hB' := latinMinor_charge hp hB (fun e => by specialize hs e; omega) ha hu
    (right_ne_zero_of_mul hn') hb hl h₀ h₂
  have hH : (p : ℤ)^#H ∣ latinRowsWeight 1 p a x.1 := by
    rw [← prod_const]
    apply dvd_trans _ (prod_dvd_prod_of_subset H univ _ (subset_univ H))
    apply prod_dvd_prod_of_dvd
    intro i hi
    exact latinOrdinary_cost hp hc hx hr hn
      (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
  have he : latinCharge a g b (x.1+x.2.1) ≤
      (∑ i ∈ L, x.1 (i,w)) + (∑ i ∈ L, x.2.1 (i,w)) + #H := by
    unfold latinCharge
    rw [← sum_filter_add_sum_filter_not S (fun i => latinDeg x.1 i = p)]
    simp only [Finsupp.add_apply,← sum_add_distrib]
    apply Nat.add_le_add_left
    have ht := sum_le_sum (s := H) (f := fun i => x.1 (i,w)+x.2.1 (i,w)) (g := fun _ => 1)
      (fun i _ => by specialize hs (i,w); omega)
    simpa using ht
  apply dvd_trans (pow_dvd_pow _ he)
  rw [pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul hA' hB') (dvd_mul_of_dvd_left hH _)

theorem latinSwitched_moving (hp : 5 ≤ p) (hk : 0 < k) (hm : m < p) (hm' : 0 < m)
    (hc : Fintype.card I = 2*p+q)
    {g : LongRot p k} {x : LatinTriple I} (hx : x ∈ latinAll I)
    (hr : LatinRegular q x.2.2)
    (hA : LatinFixed g x.1) (hB : LatinFixed g x.2.1)
    {a u v : I} (ha : latinMove m g.1 a = a)
    (hu : latinMove m g.2 u = u) (hv : latinMove m g.2 v = v)
    (hg : ∀ i, g.1 i ≠ 0)
    {C : LatinBoard I} (hC : LatinRegular m C) (hf : LatinFixed g C)
    (hs : ∀ e, (x.1+x.2.1) e + C e ≤ 1) :
    (p : ℤ)^2 ∣ latinSwitched p a u v x := by
  by_cases hm₂ : m = 1
  · subst m
    have hw := latinFully_moving hf hC hg
    rw [latinOnlyStill hg ha,latinOnlyStill hw hu,latinOnlyStill hw hv]
    exact latinSingleton_full hp hk hc hx hr hA hB hg hw
  simp only [Finsupp.add_apply] at hs
  have h₁ := latinCorner_minor hp hm (by omega) hA hf hC
    (fun e => by specialize hs e; omega) hg ha hv
  have h₂ := latinCorner_minor hp hm (by omega) hB hf hC
    (fun e => by specialize hs e; omega) hg ha hu
  rw [sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul h₁ h₂) _

end GraphMatroidZenith
