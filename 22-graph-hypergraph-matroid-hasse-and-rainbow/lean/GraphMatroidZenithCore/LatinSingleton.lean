import GraphMatroidZenithCore.LatinExtreme

/-! With a single fixed point the opposite cofactor is a regular determinant
of order divisible by the prime. Its first possible digit is therefore zero. -/

namespace GraphMatroidZenith
open Finset Matrix GraphMatroidUltimate

variable {p k : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k 1
local notation "M" => Fin k × ZMod p

theorem latinSingleton_minor (hk : 0 < k) {B : LatinBoard I}
    (hc : ∀ i, B (i, Sum.inr 0) = 0)
    (hr : ∀ i : M, latinDeg B (Sum.inl i) = p)
    (ht : ∀ j : M, latinCol B (Sum.inl j) = p) :
    (p : ℤ)^2 ∣ (latinMatrix ℤ B).adjugate (Sum.inr 0) (Sum.inr 0) := by
  let D : Matrix M M ℤ := Matrix.of fun i j => B (Sum.inl i, Sum.inl j)
  have hrow (i : M) : ∑ j : M, B (Sum.inl i,Sum.inl j) = p := by
    have hh := hr i
    unfold latinDeg at hh
    rw [Fintype.sum_sum_type] at hh
    simpa [Fintype.sum_unique, hc, show (default : Fin 1) = 0 by rfl] using hh
  have hcol (j : M) : ∑ i : M, B (Sum.inl i,Sum.inl j) = p := by
    have hh (l : M) : (∑ i : M, B (Sum.inl i,Sum.inl l)) ≤ p := by
      have h := ht l
      unfold latinCol at h
      rw [Fintype.sum_sum_type] at h
      omega
    apply (sum_eq_sum_iff_of_le (s := univ) (fun l _ => hh l)).mp _ j (mem_univ j)
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => hrow i)
  have hD : (p : ℤ)^2 ∣ D.det := by
    have hr' (i : M) : ∑ j, D i j = (p : ℤ) := by
      simp only [D,of_apply,← Nat.cast_sum,hrow]
    have hc' (j : M) : ∑ i, D i j = (p : ℤ) := by
      simp only [D,of_apply,← Nat.cast_sum,hcol]
    let i : M := (⟨0,hk⟩,0)
    have hh : (p : ℤ) ∣ (Fintype.card M : ℤ) := by
      rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]
      exact dvd_mul_left _ _
    apply (dvd_sub_left _).mp (latinMinor_mod p D i hr' hc')
    rw [sq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hh) _
  have hmat : (latinMatrix ℤ B).updateRow (Sum.inr 0) (Pi.single (Sum.inr 0) 1) =
      Matrix.fromBlocks D 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext (i|i) (j|j)
    · simp [updateRow_apply,latinMatrix,D]
    · have hj : j = 0 := Subsingleton.elim _ _
      simp [hj,updateRow_apply,latinMatrix,hc]
    · have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      simp [hi,hj]
  rwa [Matrix.adjugate_apply,hmat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

theorem latinMoved {v : LongStep p k} (hv : ∀ i, v i ≠ 0) (u : M) :
    latinMove 1 v (Sum.inl u) ≠ Sum.inl u := by
  rcases u with ⟨i,j⟩
  simp [latinMove,hv]

theorem latinOnlyStill {v : LongStep p k} (hv : ∀ i, v i ≠ 0)
    {a : I} (ha : latinMove 1 v a = a) : a = Sum.inr 0 := by
  rcases a with a|a
  · exact (latinMoved hv a ha).elim
  · rw [show a = 0 by exact Subsingleton.elim _ _]

omit [Fact p.Prime] in
theorem latinTwoFactors {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ)
    {i j : ι} (hij : i ≠ j) (hi : (p : ℤ) ∣ f i) (hj : (p : ℤ) ∣ f j) :
    (p : ℤ)^2 ∣ ∏ t, f t := by
  apply dvd_trans _ (prod_dvd_prod_of_subset {i,j} univ f (subset_univ _))
  rw [sq,prod_pair hij]
  exact mul_dvd_mul hi hj

theorem latinSingleton_full (hp : 5 ≤ p) (hk : 0 < k)
    {g : LongRot p k} {x : LatinTriple I} {q : ℕ}
    (ht : Fintype.card I = 2*p+q)
    (hx : x ∈ latinAll I) (hr : LatinRegular q x.2.2)
    (hA : LatinFixed g x.1) (hB : LatinFixed g x.2.1)
    (hu : ∀ i, g.1 i ≠ 0) (hv : ∀ i, g.2 i ≠ 0) :
    (p : ℤ)^2 ∣ latinSwitched p (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) x := by
  let a : I := Sum.inr 0
  by_contra hn
  have hne : latinSwitched p a a a x ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
  have he (i : M) : latinDeg x.1 (Sum.inl i) = p := by
    by_contra hh
    let u : I := Sum.inl i
    let v := latinMove 1 g.1 u
    have hvu : v ≠ u := latinMoved hu _
    have hv' : latinDeg x.1 v = latinDeg x.1 u := by
      unfold latinDeg
      conv_lhs => rw [← Equiv.sum_comp (latinMove 1 g.2)]
      exact sum_congr rfl (fun _ _ => hA _ _)
    have hu' : latinDeg x.1 u ≠ p := hh
    apply hn
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    apply latinTwoFactors _ hvu
    · exact latinOrdinary_cost hp ht hx hr hne (show v ≠ a by simp [v,u,a,latinMove])
        (hv'.symm ▸ hu')
    · exact latinOrdinary_cost hp ht hx hr hne (show u ≠ a by simp [u,a]) hu'
  have ht' (j : M) : latinCol x.2.1 (Sum.inl j) = p := by
    by_contra hh
    let u : I := Sum.inl j
    let v := latinMove 1 g.2 u
    have hvu : v ≠ u := latinMoved hv _
    have hv' : latinCol x.2.1 v = latinCol x.2.1 u := by
      unfold latinCol
      conv_lhs => rw [← Equiv.sum_comp (latinMove 1 g.1)]
      exact sum_congr rfl (fun _ _ => hB _ _)
    have hu' : latinCol x.2.1 u ≠ p := hh
    have h₁ : u ≠ a := by simp [u,a]
    have h₂ : v ≠ a := by simp [v,u,a,latinMove]
    apply hn
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    apply latinTwoFactors _ hvu
    · exact latinColumn_cost hp ht hx hr hne h₂ h₂ (hv'.symm ▸ hu')
    · exact latinColumn_cost hp ht hx hr hne h₁ h₁ hu'
  have he' (i : M) : latinDeg x.2.1 (Sum.inl i) = p := by
    have hh := (latinDegrees_pair ht hx hr (Sum.inl i)).1
    rw [he i] at hh
    omega
  exact hn (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (latinSingleton_minor hk (latinEmpty hne) he' ht') _) _)

theorem latinFully_moving {g : LongRot p k} {C : LatinBoard I}
    (h : LatinFixed g C) (hc : LatinRegular 1 C) (hg : ∀ i, g.1 i ≠ 0) :
    ∀ i, g.2 i ≠ 0 := by
  have he := latinStill_count (Fact.out : p.Prime).one_lt (by decide) h hc
  rw [latinStill_size,latinStill_size,show latinStill g.1 = ∅ by simp [latinStill,hg],
    card_empty,zero_mul] at he
  have hv := Nat.mul_right_cancel (Fact.out : p.Prime).pos
    (show #(latinStill g.2) * p = 0 * p by omega)
  intro i hi
  have h' : 0 < #(latinStill g.2) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  omega

end GraphMatroidZenith
