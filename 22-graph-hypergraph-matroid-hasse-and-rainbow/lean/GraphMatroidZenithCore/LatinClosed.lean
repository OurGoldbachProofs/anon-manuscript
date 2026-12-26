import GraphMatroidZenithCore.LatinOrbitTotal

/-! Close an expansion by the short color. The complementary board is
determined by the long colors, so no extra orbit labels are needed. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

variable {p k m s t e : ℕ} [Fact p.Prime]
variable {a : LatinIndex p k m} {P : LatinVars (LatinIndex p k m) ℤ}

def LatinExpansion.close (L : LatinExpansion a s t e P) (x : L.X) :=
  if L.board x ≤ latinJ (LatinIndex p k m) then
    L.weight x * latinPower ℤ m (latinJ (LatinIndex p k m) - L.board x)
  else 0

local notation "I" => LatinIndex p k m

theorem LatinExpansion.closed_sum (L : LatinExpansion a s t e P) :
    (P * (latinX I ℤ).det ^ m).coeff (latinJ I) = ∑ x, L.close x := by
  have hh : LatinAgrees ((latinX I ℤ).det ^ m) ((latinX I ℤ).det ^ m) := fun _ _ => rfl
  rw [L.agrees.mul hh _ le_rfl,latinSeries,Finset.sum_mul,coeff_sum]
  apply sum_congr rfl
  intro x _
  rw [coeff_monomial_mul']
  rfl

theorem LatinExpansion.close_invariant (L : LatinExpansion a s t e P) (hp : 5 ≤ p)
    (g : LongRot p k) (x : L.X) : L.close (L.act g x) = L.close x := by
  simp only [close,L.renamed,L.invariant,latinRename_le_iff,latinRename_rest,
    latinPower_rename,latinMove_sign hp,Units.val_one,one_mul,one_pow]

theorem LatinExpansion.close_dvd (L : LatinExpansion a s t e P) (x : L.X)
    {v : ℕ} (h : (p : ℤ)^v ∣ L.weight x) : (p : ℤ)^v ∣ L.close x := by
  unfold close
  split
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_zero _

theorem LatinExpansion.close_complement (L : LatinExpansion a s t e P) (x : L.X)
    (g : LongRot p k) (hx : L.act g x = x) (hn : L.close x ≠ 0) :
    ∃ D, LatinRegular m D ∧ LatinFixed g D ∧ ∀ i, L.board x i + D i = 1 := by
  let D := latinJ I - L.board x
  have hd : L.board x ≤ latinJ I := by
    by_contra he
    simp [close,he] at hn
  have hs (i : I × I) : L.board x i + D i = 1 := by
    change (L.board x + D) i = 1
    rw [show L.board x + D = latinJ I from add_tsub_cancel_of_le hd,latinJ_apply]
  rw [close,ite_eq_left hd] at hn
  have hr := latinPower_regular (d := D) (fun i => by specialize hs i; omega)
    (right_ne_zero_of_mul hn)
  refine ⟨D,hr,latinFixed_of_rename ?_,hs⟩
  unfold D
  rw [← latinRename_rest,← L.renamed,hx]

theorem latinCharge_total {g : LongRot p k} {b : Fin k} (hb : g.2 b ≠ 0) (hm : m < p)
    {C D : LatinBoard I} (hr : LatinRegular m C) (hf : LatinFixed g C)
    (hs : ∀ i, D i + C i = 1) :
    #(latinStill g.1) * p + m ≤ latinCharge a g b D + 1 := by
  let S := latinRowsStill m g.1
  have h : latinCharge a g b D = #(S.erase a) := by
    have h' (i : I) (hi : i ∈ S.erase a) : D (i,Sum.inl (b,0)) = 1 := by
      have he := hs (i,Sum.inl (b,0))
      rw [latinShort hf hr hm (mem_filter.mp (mem_erase.mp hi).2).2 hb 0,add_zero] at he
      exact he
    rw [latinCharge,sum_congr rfl h']
    simp
  rw [h,← latinStill_size (m := m)]
  change #S ≤ _
  by_cases ha : a ∈ S
  · rw [card_erase_of_mem ha]; omega
  · rw [erase_eq_of_notMem ha]; omega

omit [Fact p.Prime] in
theorem latinCharge_estimate {z w : ℕ} (hp : 5 ≤ p) (hk : k < p) (hm : 0 < m)
    (he : k = 2*s+t+e) (ht : t ≤ 1)
    (hz : 1 ≤ z) (hw : z*p+m ≤ w+1) :
    t+(k+k/2+z+1) ≤ 2*s+t+e+w := by
  have h : p + 5 * (z-1) ≤ z*p := by
    have h' := Nat.mul_le_mul_left (z-1) hp
    have hh := Nat.sub_add_cancel hz
    nlinarith
  omega

theorem latinFull_estimate (hk : 2 ≤ k) (hm₁ : m = 1 → 3 ≤ k)
    (he : k = 2*s+t+e) (ht : t ≤ 1) :
    k+k/2+1 ≤ latinFullCost m s t e := by
  unfold latinFullCost
  split <;> omega

theorem LatinExpansion.close_fixed (L : LatinExpansion a s t e P)
    (hp : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k) (hm : m < p) (hm' : 0 < m)
    (hm₁ : m = 1 → 3 ≤ k) (he : k = 2*s+t+e) (ht : t ≤ 1)
    (x : L.X) (g : LongRot p k) (hx : L.act g x = x) (hg : g ≠ 0) :
    (p : ℤ)^(k+k/2+#(latinStill g.1)+1) ∣ L.close x := by
  by_cases hn : L.close x = 0
  · simp [hn]
  obtain ⟨C,hC,hf,hs⟩ := L.close_complement x g hx hn
  apply L.close_dvd
  by_cases hv : ∀ i, g.1 i ≠ 0
  · rw [show latinStill g.1 = ∅ by simp [latinStill,hv],card_empty,add_zero]
    exact dvd_trans (pow_dvd_pow _ (latinFull_estimate hk' hm₁ he ht))
      (L.moving x g hx hv C hC hf (fun i => (hs i).le))
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    have hz : 1 ≤ #(latinStill g.1) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨b,hb⟩ := (latinActive hf hC hm hm' hg).2
    have hw := latinCharge_total (a := a) hb hm hC hf hs
    have hh := dvd_trans (pow_dvd_pow (p : ℤ) (latinCharge_estimate hp hk hm' he ht hz hw))
      (L.charged x g hx b hb)
    rw [pow_add _ t] at hh
    exact (mul_dvd_mul_iff_left (pow_ne_zero t (by omega : (p : ℤ) ≠ 0))).mp hh

theorem LatinExpansion.closed_bound (L : LatinExpansion a s t e P)
    (hp : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k) (hm : m < p) (hm' : 0 < m)
    (hm₁ : m = 1 → 3 ≤ k) (he : k = 2*s+t+e) (ht : t ≤ 1) :
    (p : ℤ)^(3*k+k/2) ∣ (P * (latinX I ℤ).det ^ m).coeff (latinJ I) := by
  rw [L.closed_sum,show 3*k+k/2 = 2*k+(k+k/2) by omega]
  apply longOrbitSum L.act _ (k+k/2) L.zero L.add (L.close_invariant hp)
  · intro x
    exact L.close_dvd x (dvd_trans (pow_dvd_pow _ (by omega)) (L.ordinary x))
  · exact L.close_fixed hp hk hk' hm hm' hm₁ he ht
  · intro x g hx hg hz
    by_contra hn
    obtain ⟨_,hC,hf,_⟩ := L.close_complement x g hx hn
    obtain ⟨b,hb⟩ := (latinActive hf hC hm hm' hg).1
    exact hb (by rw [hz]; rfl)

end GraphMatroidZenith
