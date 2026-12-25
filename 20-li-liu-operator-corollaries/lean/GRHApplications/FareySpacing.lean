module

public import GRHApplications.Circle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Farey
noncomputable section

open Finset

/-- Reduced approximation, including the integer translate needed at both ends
of a period. The numerator is zero when the denominator is one. -/
theorem approximate (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (r b : ℕ) (k : ℤ), 1 ≤ r ∧ r ≤ 2 * Q ∧ b ∈ residues r ∧
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Q:ℝ) * r) := by
  obtain ⟨t, ht, hu⟩ := Real.exists_rat_abs_sub_le_and_den_le α
    (show 0 < 2*Q by positivity)
  have hd : 0 < (t.den : ℤ) := by exact_mod_cast t.pos
  have hn := Int.emod_nonneg t.num hd.ne'
  have hl := Int.emod_lt_of_pos t.num hd
  let b := (t.num % (t.den:ℤ)).natAbs
  let k : ℤ := t.num / t.den
  have hbk : (b : ℤ) + k*t.den = t.num := by
    unfold b k
    rw [Int.natAbs_of_nonneg hn, Int.emod_add_ediv_mul]
  have hb : b < t.den := by
    simpa [b] using Int.natAbs_lt_natAbs_of_nonneg_of_lt hn hl
  have hc : b.Coprime t.den := by
    have hg := Int.gcd_emod t.num (t.den:ℤ)
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_natCast] at hg
    exact hg.trans t.reduced
  refine ⟨t.den, b, k, t.pos, hu, mem_filter.mpr ⟨mem_range.mpr hb, hc⟩, ?_⟩
  have ht' : α - (b:ℝ)/t.den - k = α - (t:ℝ) := by
    rw [Rat.cast_def, ← hbk]
    push_cast
    have hd' : (0:ℝ) < t.den := by exact_mod_cast t.pos
    field_simp
    ring
  rw [ht']
  push_cast at ht
  exact ht.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- Uniform separation for distinct representatives of the same denominator. -/
theorem spacing {d i j : ℕ} (hi : i < d) (hj : j < d) (hne : i ≠ j)
    (α : ℝ) (u v : ℤ) :
    1 / (d:ℝ) ≤ |(α - (i:ℝ)/d - u) - (α - (j:ℝ)/d - v)| := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne' : (j:ℤ) - i + (v-u)*d ≠ 0 := by
    intro h
    have h1 : (j:ℤ) + (v-u)*d = i := by linarith
    have h2 := congrArg (fun x : ℤ => x % d) h1
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at h2
    exact hne (Int.natCast_inj.mp h2.symm)
  have hh : (1:ℤ) ≤ |(j:ℤ) - i + (v-u)*d| := Int.add_one_le_iff.mpr (abs_pos.mpr hne')
  rw [div_le_iff₀ hd, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd,
    show (α - (i:ℝ)/d - u - (α - (j:ℝ)/d - v)) * (d:ℝ) =
      (j:ℝ) - i + (v-u)*d by field_simp; ring]
  exact_mod_cast hh

theorem reduced_spacing {q r a b : ℕ} (ha : a ∈ residues q) (hb : b ∈ residues r)
    (hne : ¬ (q = r ∧ a = b)) (α : ℝ) (u v : ℤ) :
    1 / ((q:ℝ)*r) ≤ |(α - (a:ℝ)/q - u) - (α - (b:ℝ)/r - v)| := by
  obtain ⟨ha', hc⟩ := mem_filter.mp ha
  obtain ⟨hb', hd⟩ := mem_filter.mp hb
  have haq := mem_range.mp ha'
  have hbr := mem_range.mp hb'
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  have hne' : a*r ≠ b*q := by
    intro h
    have hqr : q ∣ r := hc.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left q b)
    have hrq : r ∣ q := hd.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left r a)
    have eq := Nat.dvd_antisymm hqr hrq
    subst r
    exact hne ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h⟩
  have h := spacing (Nat.mul_lt_mul_of_pos_right haq hr)
    (by rw [Nat.mul_comm q]; exact Nat.mul_lt_mul_of_pos_right hbr hq) hne' α u v
  push_cast at h
  rwa [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hr.ne'), mul_comm (q:ℝ),
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hq.ne'), mul_comm (r:ℝ)] at h

/-- If the chosen denominator is at most twice the truncation parameter,
every other retained fraction is separated from the evaluation point. -/
theorem separated {Q q r a b : ℕ} (hq : q ≤ Q) (hr : r ≤ 2*Q)
    (ha : a ∈ residues q) (hb : b ∈ residues r) (hne : ¬ (q = r ∧ a = b))
    {α : ℝ} (u : ℤ) {v : ℤ} (hc : |α - (b:ℝ)/r - v| ≤ 1 / (2 * (Q:ℝ) * r)) :
    1 / (4 * (q:ℝ) * Q) ≤ |α - (a:ℝ)/q - u| := by
  have hq0 := mem_range.mp (mem_filter.mp ha).1
  have hr0 := mem_range.mp (mem_filter.mp hb).1
  have hpq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := (reduced_spacing ha hb hne α u v).trans (abs_sub _ _)
  have he' : 1 / (4 * (q:ℝ) * Q) + 1 / (2 * (Q:ℝ) * r) ≤ 1 / ((q:ℝ)*r) := by
    have hs : (q:ℝ) ≤ Q := by exact_mod_cast hq
    have ht : (r:ℝ) ≤ 2 * Q := by exact_mod_cast hr
    field_simp
    linarith
  linarith only [hc, he, he']

def displacement (α : ℝ) (q a : ℕ) :=
  α - (a:ℝ)/q - round (α - (a:ℝ)/q)

/-- Strictly less than half a mesh picks at most one residue, even across
the endpoint of the period. -/
theorem unique_near (α : ℝ) (q : ℕ) :
    ((residues q).filter fun a => |displacement α q a| < 1 / (2 * (q:ℝ))).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ha, ha'⟩ := mem_filter.mp ha
  obtain ⟨hb, hb'⟩ := mem_filter.mp hb
  by_contra hne
  have h := (spacing (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
    hne α (round (α - (a:ℝ)/q)) (round (α - (b:ℝ)/q))).trans (abs_sub _ _)
  have he : 1 / (2 * (q:ℝ)) + 1 / (2 * (q:ℝ)) = 1 / (q:ℝ) := by ring
  unfold displacement at ha' hb'
  linarith only [ha', hb', h, he]

end
end GRHApplications.Farey
