import CondensedAnalytic.OperatorIdeals.C3Buckets
import CondensedAnalytic.OperatorIdeals.C3GeoHash

/-! Bounded cost and entrywise precision for sparse correction matrices. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m b L : ℕ}

def payload (f : Fin m → ι → Fin b) (E : ι → ι → ℝ) (a : Fin m) (t : Fin b) (h : ι) :=
  ∑ z, if f a z = t then E z h else 0

lemma spill_bound {S : ι → Finset ι} {E : ι → ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ i h, |E i h| ≤ c) (hz : ∀ i h, i ∉ S h → E i h = 0)
    {f : Fin m → ι → Fin b} (hf : ∀ i h, (univ.filter (fun z : Fin m × ι =>
      z.2 ∈ S h ∧ z.2 ≠ i ∧ f z.1 z.2 = f z.1 i)).card ≤ L)
    (i h : ι) :
    ∑ a, |payload f E a (f a i) h - E i h| ≤ L * c := by
  let P (z : Fin m × ι) := z.2 ∈ S h ∧ z.2 ≠ i ∧ f z.1 z.2 = f z.1 i
  have hrow (a : Fin m) : payload f E a (f a i) h - E i h =
      ∑ z, if P (a,z) then E z h else 0 := by
    have he : E i h = ∑ z, if z = i then E z h else 0 := by simp
    conv_lhs => rhs; rw [he]
    rw [payload,← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases hi : z = i
    · subst z
      simp [P]
    by_cases hs : z ∈ S h
    · simp [P,hi,hs]
    simp [P,hi,hz _ _ hs]
  have hcard : ((univ.filter P).card : ℝ) ≤ L := by exact_mod_cast hf i h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hc)
  rw [← nsmul_eq_mul, ← sum_const, sum_filter,Fintype.sum_prod_type]
  apply sum_le_sum
  intro a _
  rw [hrow]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  change |if P (a,z) then E z h else 0| ≤ if P (a,z) then c else 0
  by_cases hP : P (a,z) <;> simp [hP,hE]

theorem dilute {S : ι → Finset ι} {E : ι → ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ i h, |E i h| ≤ c) (hz : ∀ i h, i ∉ S h → E i h = 0)
    {f : Fin m → ι → Fin b} (hm : 0 < m) (hf : ∀ i h, (univ.filter (fun z : Fin m × ι =>
      z.2 ∈ S h ∧ z.2 ≠ i ∧ f z.1 z.2 = f z.1 i)).card ≤ L) :
    ∃ F : ι → ι → ℝ, HalfCost F (m * (b:ℝ) * Fintype.card ι * ((1+L)*c)) ∧
      ∀ i h, |F i h - E i h| ≤ (m:ℝ)⁻¹ * (L*c) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hb := spill_bound hc hE hz hf
  refine ⟨bucket f (payload f E),?_,?_⟩
  · refine (bucket_cost f (payload f E) (c := (1+L)*c) (by positivity) ?_).mono (by simp)
    intro a t h
    by_cases ht : ∃ i, f a i = t
    · obtain ⟨i,rfl⟩ := ht
      have h1 := (single_le_sum (f := fun x => |payload f E x (f x i) h - E i h|)
        (fun _ _ => abs_nonneg _) (mem_univ a)).trans (hb i h)
      rw [add_mul,one_mul,add_comm]
      linarith only [(abs_sub_abs_le_abs_sub _ _).trans h1,hE i h]
    push Not at ht
    simp [payload,ht]
    positivity
  intro i h
  have he : (m:ℝ)⁻¹ * (∑ _ : Fin m, E i h) = E i h := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hm'.ne']
  rw [bucket,Fintype.card_fin]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (inv_pos.mpr hm')]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (hb i h))
    (inv_pos.mpr hm').le

variable {p j : ℕ}

theorem repair (hp : 3 ≤ p) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hn : Fintype.card ι = p^13)
    (hl : p^26 * 3^64 < 2^L) (S : ι → Finset ι)
    (hs : ∀ i, (S i).card ≤ 64*p^(13-3*j)) (E : ι → ι → ℝ)
    (hz : ∀ i h, i ∉ S h → E i h = 0)
    (hE : ∀ i h, |E i h| ≤ 21 * (p:ℝ)^j / (p:ℝ)^5) :
    ∃ F : ι → ι → ℝ, HalfCost F (21*(1+L)*(p:ℝ)^21) ∧
      ∀ i h, |F i h - E i h| ≤ 21*(L:ℝ)/(p:ℝ)^5 := by
  obtain ⟨f,hf⟩ := sparse_hash hp hj hj' hn hl S hs
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm := pow_pos (by omega : 0 < p) j
  obtain ⟨F,hF,herr⟩ := dilute (by positivity) hE hz hm hf
  refine ⟨F,hF.mono ?_,fun i h => (herr i h).trans_eq ?_⟩
  · rw [hn]
    push_cast
    have he : (p:ℝ)^(13-2*j)*(p:ℝ)^j*(p:ℝ)^j = (p:ℝ)^13 := by
      rw [← pow_add,← pow_add,show 13-2*j+j+j=13 by omega]
    field_simp
    linarith only [he]
  push_cast
  field_simp

end CondensedAnalytic.OperatorIdeals.C3
