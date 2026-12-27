import Mathlib
import OddCoveringSystemsDistortion.CoverFibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def sqScore (N : ℕ) (a : ℕ → ℕ) (x : ℕ) : ℚ :=
  ∑ d ∈ N.divisors, mark d (a d) x

def sqNew (N p : ℕ) (a : ℕ → ℕ) (x : ℕ) : ℚ :=
  ∑ d ∈ N.divisors, mark (d*p) (a (d*p)) x

def sqHinge (t u : ℚ) : ℚ := max 0 (u-t)

theorem sqScore_mul {N p : ℕ} (h : Nat.Coprime p N) (hp : p.Prime) (a : ℕ → ℕ)
    (x y : ℕ) :
    sqScore (N*p) a (x + N*y) = sqScore N a x + sqNew N p a (x + N*y) := by
  unfold sqScore sqNew
  rw [h.symm.divisors_mul, Finset.sum_map]
  change (∑ e ∈ (N.divisors ×ˢ p.divisors).attach,
      mark (e.val.1 * e.val.2) (a (e.val.1 * e.val.2)) (x + N*y)) = _
  rw [Finset.sum_attach (f := fun e : ℕ × ℕ => mark (e.1 * e.2) (a (e.1 * e.2)) (x + N*y)),
    Finset.sum_product, hp.divisors, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_pair (by exact hp.ne_one.symm), mul_one, mark_lift (Nat.mem_divisors.mp hd).1]

theorem sqNew_le (N p : ℕ) (a : ℕ → ℕ) (x y : ℕ) :
    sqNew N p a (x + N*y) ≤ sqScore N (fun d => a (d*p)) x := by
  apply Finset.sum_le_sum
  intro d hd
  exact (mark_down (dvd_mul_right d p)).trans_eq (mark_lift (Nat.mem_divisors.mp hd).1 _ _ _)

theorem sqNew_nonneg (N p : ℕ) (a : ℕ → ℕ) (x : ℕ) :
    0 ≤ sqNew N p a x :=
  Finset.sum_nonneg (fun _ _ => (mark_bounds _ _ _).1)

theorem sqNew_mean {N p : ℕ} (h : Nat.Coprime p N) (hp : p.Prime) (a : ℕ → ℕ)
    (x : ℕ) :
    meanR p (fun y => sqNew N p a (x + N*y)) ≤ 1 / (p : ℚ) * sqScore N (fun d => a (d*p)) x := by
  unfold sqNew sqScore
  rw [mean_sum p N.divisors (fun d y => mark (d*p) (a (d*p)) (x + N*y)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hn : Nat.ModEq d x (a (d*p))
  · rw [mark_eq_one hn, mul_one]
    exact (mean_mono (fun y _ => mark_down (dvd_mul_left p d))).trans
      (mean_mark hp.pos (dvd_refl p) h _ _)
  · rw [mark_eq_zero hn, mul_zero]
    apply le_trans _ (mean_const hp.pos 0).le
    exact mean_mono (fun y _ => (mark_down (dvd_mul_right d p)).trans_eq <|
      (mark_lift (Nat.mem_divisors.mp hd).1 _ _ _).trans (mark_eq_zero hn))

theorem sqChord (t u v : ℚ) (hv : 0 ≤ v) :
    ∃ m : ℚ, 0 ≤ m ∧ sqHinge t (u+v) = sqHinge t u + m * v ∧
      ∀ z : ℚ, 0 ≤ z → z ≤ v → sqHinge t (u+z) ≤ sqHinge t u + m*z := by
  unfold sqHinge
  by_cases h : t ≤ u
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · rw [max_eq_right (by linarith : 0 ≤ u+v-t), max_eq_right (by linarith : 0 ≤ u-t)]
      ring
    intro z hz _
    rw [max_eq_right (by linarith : 0 ≤ u+z-t), max_eq_right (by linarith : 0 ≤ u-t)]
    linarith
  by_cases he : u+v ≤ t
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [max_eq_left (by linarith : u+v-t ≤ 0), max_eq_left (by linarith : u-t ≤ 0)]
      ring
    intro z _ hz
    rw [max_eq_left (by linarith : u+z-t ≤ 0), max_eq_left (by linarith : u-t ≤ 0)]
    linarith
  have hv' : 0 < v := by linarith
  have hm : 0 ≤ (u+v-t)/v := div_nonneg (by linarith) hv
  refine ⟨(u+v-t)/v, hm, ?_, ?_⟩
  · rw [max_eq_right (by linarith : 0 ≤ u+v-t), max_eq_left (by linarith : u-t ≤ 0),
      div_mul_cancel₀ _ hv'.ne', zero_add]
  intro z hz hz'
  rw [max_eq_left (by linarith : u-t ≤ 0), zero_add]
  apply max_le (mul_nonneg hm hz)
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hz')]

theorem sqMidpoint (t u v : ℚ) :
    sqHinge t (u+v) ≤ (sqHinge t (2*u) + sqHinge t (2*v))/2 := by
  unfold sqHinge
  exact max_le (by positivity)
    (by linarith [le_max_right 0 (2*u-t), le_max_right 0 (2*v-t)])

theorem sqWeightedHinge {p : ℕ} {w z : ℕ → ℚ} {u v b t : ℚ}
    (hw : ∀ i < p, 0 ≤ w i) (hw1 : meanR p w = 1)
    (hz : ∀ i < p, 0 ≤ z i ∧ z i ≤ v) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hE : meanR p (fun i => w i * z i) ≤ b * v) :
    meanR p (fun i => w i * sqHinge t (u + z i)) ≤
      (1-b) * sqHinge t u + b/2 * sqHinge t (2*u) + b/2 * sqHinge t (2*v) := by
  obtain ⟨m, hm, he, hc⟩ := sqChord t u v hv
  calc
    _ ≤ meanR p (fun i => sqHinge t u * w i + m * (w i * z i)) := by
      apply mean_mono
      intro i hi
      exact (mul_le_mul_of_nonneg_left (hc _ (hz i hi).1 (hz i hi).2) (hw i hi)).trans_eq
        (by ring)
    _ ≤ sqHinge t u + m * (b * v) := by
      rw [mean_add, mean_mul, mean_mul, hw1, mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hE hm) _
    _ ≤ _ := by
      have hm' := mul_le_mul_of_nonneg_left (sqMidpoint t u v) hb
      rw [he] at hm'
      linarith

theorem sqHinge_step {N p : ℕ} (h : Nat.Coprime p N) (hp : p.Prime) (a : ℕ → ℕ)
    (x : ℕ) (w : ℕ → ℚ) (b t : ℚ) (hw : ∀ i < p, 0 ≤ w i) (hw1 : meanR p w = 1)
    (hb : 0 ≤ b) (hw' : ∀ i < p, w i ≤ b * p) :
    meanR p (fun y => w y * sqHinge t (sqScore (N*p) a (x + N*y))) ≤
      (1-b) * sqHinge t (sqScore N a x) + b/2 * sqHinge t (2 * sqScore N a x)
      + b/2 * sqHinge t (2 * sqScore N (fun d => a (d*p)) x) := by
  simp_rw [sqScore_mul h hp]
  apply sqWeightedHinge (z := fun y => sqNew N p a (x + N*y)) hw hw1
    (fun i _ => ⟨sqNew_nonneg _ _ _ _, sqNew_le _ _ _ _ i⟩)
    ((sqNew_nonneg _ _ _ _).trans (sqNew_le N p a x 0)) hb
  apply le_trans (mean_mono (fun i hi => mul_le_mul_of_nonneg_right (hw' i hi)
    (sqNew_nonneg _ _ _ _)))
  rw [mean_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (sqNew_mean h hp a x) (by positivity : 0 ≤ b * p))
  have hh : (0 : ℚ) < p := by exact_mod_cast hp.pos
  exact le_of_eq (by field_simp)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.sqScore_mul
#print axioms OddCoveringSystemsDistortion.sqNew_le
#print axioms OddCoveringSystemsDistortion.sqNew_nonneg
#print axioms OddCoveringSystemsDistortion.sqNew_mean
#print axioms OddCoveringSystemsDistortion.sqChord
#print axioms OddCoveringSystemsDistortion.sqMidpoint
#print axioms OddCoveringSystemsDistortion.sqWeightedHinge
#print axioms OddCoveringSystemsDistortion.sqHinge_step
