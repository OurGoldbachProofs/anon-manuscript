import CondensedZenith.LowerLayer
import CondensedZenith.LowerVertex

/-! Split a direction by relative size or by the sign of a coordinate pair.
Signed-layer tests remain valid under every such split. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset

def trinary (x : Vec) := ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1
abbrev Region := I → Bool → Vec → Prop
def whole : Region := fun _ _ => trinary
def orient (x y : I → Vec) (k : I) (b : Bool) := if b then y k else x k
def covers (R : Region) (x y : I → Vec) :=
  ∀ (k : I) (b : Bool) (t : ℝ), 0 < t → R k b (layer (orient x y k b) t)

lemma layerTrinary (x : Vec) (t : ℝ) : trinary (layer x t) := by
  intro i
  simp only [layer,polarity]
  split_ifs <;> simp

lemma allCovered (x y : I → Vec) : covers whole x y :=
  fun _ _ _ _ => layerTrinary _ _

structure Gate where
  term : I
  side : Bool
  signed : Bool
  i : I
  j : I

def compareAt (g : Gate) (u : Vec) : ℝ :=
  if g.signed then u g.i * u g.j else |u g.i| - |u g.j|

def restrict (R : Region) (g : Gate) (left : Bool) : Region := fun k b u =>
  R k b u ∧ (k = g.term → b = g.side →
    if left then 0 ≤ compareAt g u else compareAt g u ≤ 0)

lemma clipMag (x : Vec) (t : ℝ) (i j : I) (h : |x i| ≤ |x j|) :
    |layer x t i| ≤ |layer x t j| := by
  by_cases he : t ≤ |x i|
  · simp [layer,he,he.trans h,polarityAbs]
  simp [layer,he]

lemma clipSign (x : Vec) {t : ℝ} (ht : 0 < t) (i j : I) :
    (0 ≤ x i * x j → 0 ≤ layer x t i * layer x t j) ∧
    (x i * x j ≤ 0 → layer x t i * layer x t j ≤ 0) := by
  by_cases hi : t ≤ |x i|
  · by_cases hj : t ≤ |x j|
    · simp only [layer,hi,hj,ite_true]
      have hp := mul_pos (ht.trans_le hi) (ht.trans_le hj)
      have he : x i*x j = polarity (x i)*polarity (x j)*(|x i| * |x j|) := by
        rw [mul_mul_mul_comm,polarityMul,polarityMul]
      rw [he]
      exact ⟨fun h => nonneg_of_mul_nonneg_left h hp,
        fun h => nonpos_of_mul_nonpos_left h hp⟩
    simp [layer,hj]
  simp [layer,hi]

lemma layerCompare (g : Gate) (x : Vec) {t : ℝ} (ht : 0 < t) :
    (0 ≤ compareAt g x → 0 ≤ compareAt g (layer x t)) ∧
    (compareAt g x ≤ 0 → compareAt g (layer x t) ≤ 0) := by
  unfold compareAt
  split
  · exact clipSign x ht g.i g.j
  exact ⟨fun h => sub_nonneg.mpr (clipMag x t g.j g.i (sub_nonneg.mp h)),
    fun h => sub_nonpos.mpr (clipMag x t g.i g.j (sub_nonpos.mp h))⟩

theorem branch (g : Gate) {R : Region} {x y : I → Vec} (h : covers R x y) :
    covers (restrict R g true) x y ∨ covers (restrict R g false) x y := by
  rcases le_total 0 (compareAt g (orient x y g.term g.side)) with hp|hp
  · left
    intro k b t ht
    refine ⟨h _ _ _ ht,?_⟩
    rintro rfl rfl
    exact (layerCompare g _ ht).1 hp
  right
  intro k b t ht
  refine ⟨h _ _ _ ht,?_⟩
  rintro rfl rfl
  exact (layerCompare g _ ht).2 hp

structure Test where
  table : Mat
  offset : Vec
  coeff : Vec

def multiplier (z : Test) (k : I) : Mat :=
  Matrix.of fun i j => z.table i j + z.offset k * H i j

def cut (z : Test) : Plane :=
  ⟨z.coeff, (∑ i, ∑ j, z.table i j * H i j) + 4 * ∑ k, z.offset k⟩

def authorized (R : Region) (z : Test) :=
  ∀ k u v, R k false u → R k true v →
    probe (multiplier z k) u v ≤ z.coeff k * bill u v

lemma testFrame (z : Test) {x y : I → Vec} (h : frame x y) :
    (∑ k, probe (multiplier z k) (x k) (y k)) = (cut z).rhs := by
  have e (k : I) :
      probe (multiplier z k) (x k) (y k) = probe z.table (x k) (y k) + 4*z.offset k := by
    have he : probe (multiplier z k) (x k) (y k) =
        probe z.table (x k) (y k) + z.offset k * dots (x k) (y k) := by
      unfold probe dots
      rw [Finset.mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      rw [multiplier,Matrix.of_apply]
      ring
    rw [he,trace_four h,mul_comm (z.offset k)]
  simp_rw [e]
  rw [sum_add_distrib,← Finset.mul_sum]
  unfold cut probe
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum,h i j]

theorem validCut {R : Region} {x y : I → Vec} (h : frame x y) (hc : covers R x y)
    {z : Test} (hz : authorized R z) :
    (cut z).rhs ≤ pairing (cut z).coeff (fun i => bill (x i) (y i)) := by
  rw [← testFrame z h]
  refine sum_le_sum fun i _ => signedRectangles (x i) (y i) (multiplier z i) (z.coeff i) ?_
  exact fun s hs t ht => hz i _ _ (hc i false s hs) (hc i true t ht)

end CondensedZenith.Anisotropic
