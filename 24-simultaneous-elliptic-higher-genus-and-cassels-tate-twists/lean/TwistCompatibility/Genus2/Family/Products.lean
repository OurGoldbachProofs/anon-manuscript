import TwistCompatibility.Genus2.Family.PointInputs
import TwistCompatibility.Genus2.Family.Scalar

namespace TwistCompatibility.Genus2.Curves.SquareClass

open CurveH

theorem odd_residue {u : ℤ} (hu : ¬ 2 ∣ u.natAbs) : (u % 8).toNat % 2 = 1 := by
  have hn := mt Int.natCast_dvd.mp hu
  rw [Int.dvd_iff_emod_eq_zero] at hn
  omega

theorem residue_product (u v : ℤ) :
    (u*v%8).toNat = ((u%8).toNat * (v%8).toNat)%8 := by
  rw [←Int.ofNat_inj,Int.natCast_emod,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  exact Int.mul_emod _ _ _

theorem unit_mul {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : ¬p ∣ u.natAbs) (hv : ¬p ∣ v.natAbs) :
    unit p u ^^^ unit p v = unit p (u*v) := by
  by_cases h : p = 2
  · subst p
    simp only [unit,↓reduceIte,residue_product]
    exact two_units ⟨(u%8).toNat,by omega⟩ ⟨(v%8).toNat,by omega⟩
      (odd_residue hu) (odd_residue hv)
  · rcases jacobiSym.eq_one_or_neg_one (unit_criterion hp hu) with h1|h1 <;>
      rcases jacobiSym.eq_one_or_neg_one (unit_criterion hp hv) with h2|h2 <;>
      simp [unit,h,symbol,jacobiSym.mul_left,h1,h2]

theorem encode_add (p i j : ℕ) (u v : ℤ) :
    ((marker p * (i%2) + unit p u) ^^^ (marker p * (j%2) + unit p v)) =
      marker p * ((i+j)%2) + (unit p u ^^^ unit p v) := by
  have hu := unit_bound p u
  have hv := unit_bound p v
  rw [Nat.add_mod i j]
  unfold marker at hu hv ⊢
  split at hu
  · rename_i h
    rw [ite_eq_left h] at hv ⊢
    exact combine_four ⟨_,hu⟩ ⟨_,hv⟩ ⟨i%2,by omega⟩ ⟨j%2,by omega⟩
  · rename_i h
    rw [ite_eq_right h] at hv ⊢
    exact combine_two ⟨_,hu⟩ ⟨_,hv⟩ ⟨i%2,by omega⟩ ⟨j%2,by omega⟩

theorem finite_mul {p x y : ℕ} {a b : ℤ} (hp : p.Prime)
    (hx : FiniteCode p a x) (hy : FiniteCode p b y) :
    FiniteCode p (a*b) (x ^^^ y) := by
  obtain ⟨i,u,rfl,hu,rfl⟩ := hx
  obtain ⟨j,v,rfl,hv,rfl⟩ := hy
  refine ⟨i+j,u*v,?_,?_,?_⟩
  · rw [pow_add,mul_mul_mul_comm]
  · rw [Int.natAbs_mul,hp.dvd_mul,not_or]
    exact ⟨hu,hv⟩
  · rw [encode_add,unit_mul hp hu hv]

theorem code_mul {p x y : ℕ} {a b : ℤ} (hp : p = 0 ∨ p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : Code p a x) (hy : Code p b y) :
    Code p (a*b) (x ^^^ y) := by
  rcases hp with rfl|hp
  · simp only [Code,↓reduceIte] at hx hy ⊢
    rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with g|g
    · simp [hx,hy,h,g,(Int.mul_pos_of_neg_of_neg h g).not_gt]
    · simp [hx,hy,h,g.not_gt,Int.mul_neg_of_neg_of_pos h g]
    · simp [hx,hy,h.not_gt,g,Int.mul_neg_of_pos_of_neg h g]
    · simp [hx,hy,h.not_gt,g.not_gt,(mul_pos h g).not_gt]
  · simp only [Code,hp.ne_zero,↓reduceIte] at hx hy ⊢
    exact finite_mul hp hx hy

end TwistCompatibility.Genus2.Curves.SquareClass
