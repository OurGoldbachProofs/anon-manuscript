import AffineShiftedStrip.RecordProjection

/-! Entrywise projected estimates and summation over logarithmic corners.
The arithmetic inputs are a first moment tested by record functions and
the two pointwise truncations. No estimate on same-record differences is
needed for the projected part. -/
namespace AffineShiftedStrip.Record
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def cutoff (x : ℝ) := min (-1/2) (1-x/2)
def exponent (a α x : ℝ) := (1/2-a)*x - 1/2 + α + cutoff x/2

theorem peak {a : ℝ} (α : ℝ) (lo : 1/4 < a) (hi : a < 1/2) :
    IsGreatest (Set.range (exponent a α)) (3/4-3*a+α) := by
  constructor
  · exact ⟨3,by norm_num [exponent,cutoff]; ring⟩
  rintro _ ⟨x,rfl⟩
  unfold exponent cutoff
  rcases le_total x 3 with h|h
  · linarith only [min_le_left (-(1:ℝ)/2) (1-x/2),
      mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr h)]
  linarith only [min_le_right (-(1:ℝ)/2) (1-x/2),
    mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr h)]

theorem decay {a : ℝ} (lo : 1/4 < a) (hi : a < 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x, exponent a 0 x + ε ≤ 3/4-3*a+ε) ∧ 3/4-3*a+ε < 0 := by
  refine ⟨(3*a-3/4)/2,by linarith,?_,by linarith⟩
  intro x
  linarith only [(peak 0 lo hi).2 (Set.mem_range_self (f := exponent a 0) x)]

variable {H S ι : Type*} [Fintype H] [DecidableEq S] {s : H → S}
variable {d a α ε x : ℝ}

def shifted (s : H → S) (d a x : ℝ) (f : H → ℝ) (h : H) :=
  d ^ ((1/2-a)*x) * proj s f h

theorem projected_square {f : H → ℝ} (hd : 1 ≤ d)
    (lo : 1/4 < a) (hi : a < 1/2)
    (first : avg (fun h => |proj s f h|) ≤ d ^ (-1+2*α+ε))
    (cap : ∀ h, |f h| ≤ d ^ (cutoff x + ε)) :
    avg (fun h => (shifted s d a x f h)^2) ≤ (d ^ (3/4-3*a+α+ε))^2 := by
  have hd' : 0 < d := by linarith
  have h := interpolate s cap (by positivity) first
  simp only [shifted,mul_pow,avg_mul]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [← Real.rpow_mul_natCast hd'.le, ← Real.rpow_mul_natCast hd'.le,
    ← Real.rpow_add hd', ← Real.rpow_add hd']
  apply Real.rpow_le_rpow_of_exponent_le hd
  push_cast
  have hg := (peak α lo hi).2 (Set.mem_range_self (f := exponent a α) x)
  unfold exponent at hg
  linarith only [hg]

theorem single_process {f : H → ℝ} (hd : 1 ≤ d)
    (first : avg (fun h => |proj s f h|) ≤ d ^ (-1+ε))
    (cap : ∀ h, |f h| ≤ d ^ (-(1:ℝ)/2+ε)) :
    avg (fun h => (proj s f h)^2) ≤ d ^ (-(3:ℝ)/2 + 2*ε) := by
  have hd' : 0 < d := by linarith
  apply (interpolate s cap (by positivity) first).trans_eq
  rw [← Real.rpow_add hd']
  congr 1
  ring

variable [Fintype ι]

theorem sum_rms {u : ι → H → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ i, avg (fun h => (u i h)^2) ≤ M^2) :
    Real.sqrt (avg (fun h => (∑ i, |u i h|)^2)) ≤ Fintype.card ι * M := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have h (z : H) : (∑ i, |u i z|)^2 ≤ Fintype.card ι * ∑ i, (u i z)^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => |u i z|)
  apply (avg_mono h).trans
  rw [avg_mul,avg_sum]
  have he := sum_le_card_nsmul univ _ _ (fun i _ => hu i)
  rw [card_univ,nsmul_eq_mul] at he
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq
  ring

/-- The entrywise absolute sum also bounds every scalar functional on
the matrix that has norm at most one on each matrix unit. Constants in
the input estimates and the corner count can be absorbed into ε. -/
theorem projected_corner (x : ι → ℝ) (f : ι → H → ℝ) (hd : 1 ≤ d)
    (lo : 1/4 < a) (hi : a < 1/2) (count : (Fintype.card ι:ℝ) ≤ d ^ (ε/2))
    (first : ∀ i, avg (fun h => |proj s (f i) h|) ≤ d ^ (-1+2*α+ε/2))
    (cap : ∀ i h, |f i h| ≤ d ^ (cutoff (x i)+ε/2)) :
    Real.sqrt (avg (fun h => (∑ i, |shifted s d a (x i) (f i) h|)^2)) ≤
      d ^ (3/4-3*a+α+ε) := by
  have hd' : 0 < d := by linarith
  have he := sum_rms (u := fun i => shifted s d a (x i) (f i)) (by positivity)
    (fun i => projected_square hd lo hi (first i) (cap i))
  apply he.trans
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ d ^ (3/4-3*a+α+ε/2))).trans_eq
  rw [← Real.rpow_add hd']
  congr 1
  ring

end
end AffineShiftedStrip.Record
