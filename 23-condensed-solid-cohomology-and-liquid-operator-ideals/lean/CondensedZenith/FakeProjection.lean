import CondensedZenith.FakeWitness

/-! Möbius projections of a finite family of commuting averages.
The coefficient identities are stated on both intervals. -/

noncomputable section
open Matrix Finset
namespace CondensedZenith.Fake

variable {ι S : Type} [Fintype ι] [Fintype S] [SemilatticeInf S]
    [DecidableLE S] [DecidableEq S]

def sector (Q : S → Matrix ι ι ℝ) (a : S → S → ℝ) (u : S) :=
  ∑ t, a u t • Q t

def sumBelow (a : S → S → ℝ) : Prop :=
  ∀ u v : S, (∑ t, if t ≤ u then a t v else 0) = if v = u then 1 else 0

def sumAbove (a : S → S → ℝ) : Prop :=
  ∀ u v : S, (∑ t, if v ≤ t then a u t else 0) = if v = u then 1 else 0

variable {Q : S → Matrix ι ι ℝ} {a : S → S → ℝ}

omit [Fintype ι] in
lemma resolution (Q : S → Matrix ι ι ℝ) (ha : sumBelow a) (u : S) :
    Q u = ∑ t, if t ≤ u then sector Q a t else 0 := by
  have he (t : S) : (if t ≤ u then sector Q a t else 0) =
      ∑ v, (if t ≤ u then a t v else 0) • Q v := by
    by_cases ht : t ≤ u <;> simp [ht,sector]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul,ha u]
  simp [ite_smul]

lemma sector_action (hQ : ∀ s t, Q s * Q t = Q (s ⊓ t))
    (ha : sumBelow a) (hb : sumAbove a) (u t : S) :
    sector Q a u * Q t = if u ≤ t then sector Q a u else 0 := by
  let D := sector Q a
  have h (s : S) : a u s • (Q s * Q t) =
      ∑ v, (if v ≤ s then a u s else 0) • (if v ≤ t then D v else 0) := by
    rw [hQ,resolution Q ha,Finset.smul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hs : v ≤ s <;> by_cases ht : v ≤ t <;> simp [le_inf_iff,hs,ht,D]
  change (∑ s, a u s • Q s) * Q t = _
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc,h]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul,hb u]
  rw [sum_eq_single u]
  · simp [D]
  · intro v _ hv
    rw [ite_eq_right hv,zero_smul]
  simp

theorem orthogonal (hQ : ∀ s t, Q s * Q t = Q (s ⊓ t))
    (ha : sumBelow a) (hb : sumAbove a) (u t : S) :
    sector Q a u * sector Q a t = if u = t then sector Q a u else 0 := by
  change sector Q a u * (∑ s, a t s • Q s) = _
  rw [Finset.mul_sum]
  have h (s : S) : sector Q a u * (a t s • Q s) =
      (if u ≤ s then a t s else 0) • sector Q a u := by
    rw [mul_smul_comm,sector_action hQ ha hb]
    split <;> simp
  simp_rw [h]
  rw [← Finset.sum_smul,hb]
  simp [ite_smul]

def part (Q : S → Matrix ι ι ℝ) (b : S → ℝ) (s : S) :=
  ∑ t, if t ≤ s then b t • Q t else 0

def spectral (Q : S → Matrix ι ι ℝ) (a : S → S → ℝ) (U : Finset S) :=
  ∑ u ∈ U, sector Q a u

omit [Fintype ι] [SemilatticeInf S] [DecidableLE S] [DecidableEq S] in
theorem symmetric (ht : ∀ t, (Q t)ᵀ = Q t) (a : S → S → ℝ) (U : Finset S) :
    (spectral Q a U)ᵀ = spectral Q a U := by
  simp [spectral,sector,Matrix.transpose_sum,ht]

theorem idempotent (hQ : ∀ s t, Q s * Q t = Q (s ⊓ t))
    (ha : sumBelow a) (hb : sumAbove a) (U : Finset S) :
    spectral Q a U * spectral Q a U = spectral Q a U := by
  unfold spectral
  rw [Finset.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  simp_rw [orthogonal hQ ha hb]
  simp [hu]

theorem eigen (hQ : ∀ s t, Q s * Q t = Q (s ⊓ t))
    (ha : sumBelow a) (hb : sumAbove a) {U : Finset S}
    (hu : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → u = v) {b : S → ℝ} {c : ℝ}
    (hc : ∀ u ∈ U, b u = c) :
    spectral Q a U * (∑ v ∈ U, part Q b v) = c • spectral Q a U := by
  unfold spectral
  rw [Finset.sum_mul,Finset.smul_sum]
  refine sum_congr rfl fun u h => ?_
  rw [Finset.mul_sum]
  have he (v : S) (hv : v ∈ U) :
      sector Q a u * part Q b v =
        if u = v then c • sector Q a u else 0 := by
    rw [part,Finset.mul_sum]
    by_cases huv : u = v
    · subst v
      rw [ite_eq_left rfl,sum_eq_single u]
      · rw [ite_eq_left le_rfl,mul_smul_comm,sector_action hQ ha hb,ite_eq_left le_rfl,hc u h]
      · intro t _ ht
        split
        next htu =>
          rw [mul_smul_comm,sector_action hQ ha hb,ite_eq_right (fun he => ht (le_antisymm htu he)),
            smul_zero]
        rw [mul_zero]
      simp
    rw [ite_eq_right huv]
    refine sum_eq_zero fun t _ => ?_
    split
    next htv =>
      rw [mul_smul_comm,sector_action hQ ha hb,
        ite_eq_right (fun he => huv (hu u h v hv (he.trans htv))),smul_zero]
    rw [mul_zero]
  rw [sum_congr rfl he]
  simp [h]

end CondensedZenith.Fake
