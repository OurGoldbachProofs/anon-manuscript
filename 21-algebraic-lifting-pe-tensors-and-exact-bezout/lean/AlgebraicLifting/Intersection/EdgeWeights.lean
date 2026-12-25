import AlgebraicLifting.Intersection.EdgeVolume
import AlgebraicLifting.Intersection.FaceBasic

/-! # Directions of planar initial forms

The face convention for initial forms uses minima. The edge convention
uses maxima, hence the sign change in `weight`. Normalizing an integral
weight preserves the whole initial polynomial, including a zero row. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

open MixedVolume MvPolynomial
variable {K : Type} [Field K]

def weight (n : ℤ × ℤ) : Fin 2 → ℤ := ![-n.1,-n.2]

theorem weight_ne {n : ℤ × ℤ} (h : Int.gcd n.1 n.2 = 1) : weight n ≠ 0 := by
  intro he
  have h₁ : n.1 = 0 := by simpa [weight] using congrFun he 0
  have h₂ : n.2 = 0 := by simpa [weight] using congrFun he 1
  simp [h₁,h₂] at h

theorem weight_height (n : ℤ × ℤ) (x : Fin 2 → ℝ) :
    heightAt (weight n) x = -Polygon.pairing n (LinearEquiv.finTwoArrow ℝ ℝ x) := by
  change heightAt (weight n) x = -(n.1 * x 0 + n.2 * x 1)
  simp [weight,heightAt,Fin.sum_univ_two,add_comm]

theorem primitive_weight (w : Fin 2 → ℤ) (hw : w ≠ 0) :
    ∃ (n : ℤ × ℤ) (d : ℤ), Int.gcd n.1 n.2 = 1 ∧ 0 < d ∧
      ∀ i, w i = weight n i * d := by
  let d : ℕ := Int.gcd (w 0) (w 1)
  have hn : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨h₀,h₁⟩ := Int.gcd_eq_zero_iff.mp he
    exact hw (funext fun i => by fin_cases i <;> assumption)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left (w 0) (w 1)
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right (w 0) (w 1)
  change w 0 = d*a at ha
  change w 1 = d*b at hb
  have hd : d = d * Int.gcd a b := by
    calc
      d = Int.gcd ((d : ℤ)*a) ((d : ℤ)*b) := by rw [← ha,← hb]
      _ = _ := by rw [Int.gcd_mul_left,Int.natAbs_natCast]
  have hg : Int.gcd a b = 1 := Nat.eq_of_mul_eq_mul_left hn (hd.symm.trans (mul_one d).symm)
  refine ⟨(-a,-b),d,by simpa [Int.gcd] using hg,by exact_mod_cast hn,?_⟩
  intro i
  fin_cases i
  · simpa [weight,mul_comm] using ha
  · simpa [weight,mul_comm] using hb

theorem initial_weight (P : MixedVolume.Poly (Fin 2)) (p : MvPolynomial (Fin 2) K)
    (w : Fin 2 → ℤ) (n : ℤ × ℤ) {d : ℤ} (hd : 0 < d)
    (hw : ∀ i, w i = weight n i * d) :
    initialForm P w p = initialForm P (weight n) p := by
  have hh (x : Fin 2 → ℝ) : heightAt w x = (d : ℝ) * heightAt (weight n) x := by
    simp only [heightAt, Fin.sum_univ_two, hw, Int.cast_mul]
    ring
  have he : lowerFace P w = lowerFace P (weight n) := by
    ext x
    simp only [lowerFace,mem_ofPred_eq,hh,mul_le_mul_iff_right₀ (Int.cast_pos.mpr hd : (0 : ℝ) < d)]
  unfold initialForm
  rw [he]

theorem lower_iff (P : MixedVolume.Poly (Fin 2)) (n : ℤ × ℤ) (x : Fin 2 → ℝ) :
    x ∈ lowerFace P (weight n) ↔
      LinearEquiv.finTwoArrow ℝ ℝ x ∈ (planar P).exposed n := by
  let L := LinearEquiv.finTwoArrow ℝ ℝ
  have hm : x ∈ P.body ↔ L x ∈ (planar P).body := by
    rw [← planar_body]
    constructor
    · exact fun h => mem_image_of_mem _ h
    rintro ⟨z,hz,he⟩
    exact (L.injective he) ▸ hz
  constructor
  · rintro ⟨hx,hmin⟩
    refine ⟨hm.mp hx, le_antisymm ((planar P).le_h n (hm.mp hx)) ?_⟩
    obtain ⟨z,hz,he⟩ := ((planar P).isGreatest_h n).1
    rw [← planar_body] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [← he]
    have hl := hmin y hy
    rwa [weight_height, weight_height, neg_le_neg_iff] at hl
  rintro ⟨hx,he⟩
  refine ⟨hm.mpr hx,?_⟩
  intro y hy
  rw [weight_height,weight_height,neg_le_neg_iff, he]
  apply (planar P).le_h
  rw [← planar_body]
  exact mem_image_of_mem _ hy

end AlgebraicLifting.Intersection.Edge
