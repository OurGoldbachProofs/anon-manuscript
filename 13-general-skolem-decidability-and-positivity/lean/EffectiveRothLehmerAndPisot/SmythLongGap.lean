module

public import EffectiveRothLehmerAndPisot.SmythWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open PowerSeries
open scoped ComplexConjugate


/-- Compression to multiples of the first differing index, with either orientation. -/
def SmTest (r x y : ℝ) : Prop :=
  ∀ u v : ℝ, 1 + (x + u)^2 + (y + u*x + v)^2 < r^2 * (1 + u^2 + v^2)

lemma smTest_signed {M r : ℝ} {f : PowerSeries ℂ} (hf : SmBound M f) (hf0 : smRe f 0 = 1)
    {k : ℕ} (hk : 0 < k) (hm : M^2 < r^2) {a : ℝ} (ha : a^2 = 1) :
    SmTest r (a * smRe f k) (smRe f (k+k)) := by
  intro u v
  have h := smTriple hf hf0 hk (a*u) v
  rw [mul_pow a u, ha, one_mul, mul_assoc a u, mul_left_comm a u] at h
  have e : (a * smRe f k + u)^2 = (smRe f k + a*u)^2 := by
    linear_combination ((smRe f k)^2 - u^2) * ha
  rw [e]
  exact h.trans_lt (mul_lt_mul_of_pos_right hm (by positivity))

lemma smTest_first {r x y : ℝ} (h : SmTest r x y) (hr : 1 ≤ r) (hc : r^3 = r+1) :
    x < r - (r^2-1) := by
  let s := r^2-1
  have h1 : r*s = 1 := by dsimp [s]; nlinarith only [hc]
  have h2 := h s 0
  rw [mul_add, mul_add, mul_one, ← mul_pow, h1] at h2
  change x < r - s
  by_contra! he
  have t : r^2 ≤ (x + s)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith only [h2, t, sq_nonneg (y + s*x + 0)]

lemma smTest_lower {r x y : ℝ} (h : SmTest r x y) (hr : 1 ≤ r) (u v : ℝ) :
    0 < r*(1+u^2+v^2) + (2*v+2*u*x+u^2+y) := by
  have hr' : 0 < 2*r := by linarith
  apply pos_of_mul_pos_right _ hr'.le
  linear_combination h u v + sq_nonneg (1 + r*v) + sq_nonneg (x + u + r*u) +
    sq_nonneg (y + u*x + v + r)

lemma smTest_upper {r x y : ℝ} (h : SmTest r x y) (hr : 1 ≤ r) (u v : ℝ) :
    0 < r*(1+u^2+v^2) - (2*v+2*u*x+u^2+y) := by
  have hr' : 0 < 2*r := by linarith
  apply pos_of_mul_pos_right _ hr'.le
  linear_combination h u v + sq_nonneg (1 - r*v) + sq_nonneg (x + u - r*u) +
    sq_nonneg (y + u*x + v - r)

lemma smTest_gap {r x y z : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1)
    (hf : SmTest r x y) (hg : SmTest r (x-1) z) : x-1 < y-z := by
  let s := r^2-1
  have hx := smTest_first hf hr hc
  have h1 := smTest_lower hf hr (s-1) (-s)
  have h2 := smTest_upper hg hr (-r) s
  have hs : 0 ≤ s := by dsimp [s]; nlinarith only [hr]
  have h3 := mul_lt_mul_of_pos_left hx (show 0 < 2*s-1+2*r by linarith)
  dsimp [s] at h1 h2 h3
  linear_combination h1 + h2 + h3 + (r+1)*(3*r-4)*hc

lemma smLong_gap {r x y w z : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1)
    (hf : ∀ a : ℝ, a^2 = 1 → SmTest r (a*x) y)
    (hg : ∀ a : ℝ, a^2 = 1 → SmTest r (a*w) z)
    {a : ℝ} (ha : a^2 = 1) (hx : x-w=a) (b : ℤ) (hy : y-z=a*w+b) : False := by
  have he : a*x - a*w = 1 := by rw [← mul_sub, hx, ← sq, ha]
  rcases le_or_gt b 0 with hb | hb
  · have h := hg a ha
    rw [show a*w = a*x - 1 by linarith] at h
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    linarith only [smTest_gap hr hc (hf a ha) h, hy, he, hb']
  · have ha' : (-a)^2 = 1 := by rwa [neg_sq]
    have h := hf (-a) ha'
    rw [show -a*x = -a*w - 1 by linarith] at h
    have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    linarith only [smTest_gap hr hc (hg (-a) ha') h, hy, hb']

lemma smPlastic_upper {r : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1) : r^2 < 509/290 := by
  have ht : r < 828/625 := by
    by_contra! h
    have prod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r^2 + 828/625*r + (828/625)^2 - 1 by
      nlinarith only [hr])
    linarith only [hc, prod]
  nlinarith only [hr, ht]

#print axioms smTest_signed
#print axioms smTest_first
#print axioms smTest_lower
#print axioms smTest_upper
#print axioms smTest_gap
#print axioms smLong_gap
#print axioms smPlastic_upper

end
end EffectiveRothLehmerAndPisot
