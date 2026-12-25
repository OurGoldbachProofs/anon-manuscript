import AffineShiftedStrip.LocalPrimes
import AffineShiftedStrip.Density

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace BinaryDensity
open Polynomial Singular
open scoped Classical
abbrev Poly := Polynomial (ZMod 2)

theorem monic_of_nonzero (a : Poly) (ha : a ≠ 0) : a.Monic := by
  have hh : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact hh _ (leadingCoeff_ne_zero.mpr ha)

def monics (r : ℕ) : Finset Poly :=
  let : Fintype (Monics (ZMod 2) r) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  univ.map (Function.Embedding.subtype fun p : Poly => p.Monic ∧ p.natDegree = r)

theorem mem_monics {n : ℕ} {a : Poly} :
    a ∈ monics n ↔ a.Monic ∧ a.natDegree = n := by
  simp [monics]

theorem count_monics (r : ℕ) : (monics r).card = 2^r := by
  let : Fintype (Monics (ZMod 2) r) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  rw [monics,card_map,card_univ,monic_card]
  simp

def sqSet (n : ℕ) := (monics n).filter Squarefree

theorem square_decomposition_unique (a b x y : Poly) (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : Squarefree y) (he : a^2*x = b^2*y) :
    GCDMonoid.gcd a b = a := by
  let g := GCDMonoid.gcd a b
  have hg : g ≠ 0 := gcd_ne_zero_of_left ha
  have hga : g * (a/g) = a := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hgb : g * (b/g) = b := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hc : IsCoprime (a/g) (b/g) := isCoprime_div_gcd_div_gcd hb
  have hd : (a/g)^2*x = (b/g)^2*y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [← mul_assoc,← mul_pow,hga,← mul_assoc,← mul_pow,hgb,he]
  have hh : (a/g)^2 ∣ y :=
    hc.pow.dvd_of_dvd_mul_left ⟨x, hd.symm⟩
  have hu := hy (a/g) (by rwa [← sq])
  have hne : a/g ≠ 0 := hu.ne_zero
  rw [(monic_of_nonzero _ hne).eq_one_of_isUnit hu,mul_one] at hga
  exact hga

theorem square_convolution (n : ℕ) :
    2^n = ∑ i ∈ range (n/2+1), 2^i * (sqSet (n - 2*i)).card := by
  let s := (range (n/2+1)).sigma (α := fun _ => Poly × Poly)
    (fun i => monics i ×ˢ sqSet (n-2*i))
  have he : s.card = (monics n).card := by
    refine card_bij (fun p _ => p.2.1^2*p.2.2) ?_ ?_ ?_
    · rintro ⟨i,a,x⟩ hp
      simp only [s,mem_sigma,mem_product,sqSet,mem_filter,mem_monics,mem_range] at hp
      rcases hp with ⟨hi,⟨ha,hai⟩,⟨hx,hxi⟩,_⟩
      rw [mem_monics]
      refine ⟨(ha.pow 2).mul hx,?_⟩
      change (a^2*x).natDegree = n
      rw [natDegree_mul (pow_ne_zero _ ha.ne_zero) hx.ne_zero,natDegree_pow,hai,hxi]
      omega
    · rintro ⟨i,a,x⟩ hp ⟨j,b,y⟩ hq he
      simp only [s,mem_sigma,mem_product,sqSet,mem_filter,mem_monics] at hp hq
      rcases hp with ⟨_,⟨ha,hai⟩,_,hsx⟩
      rcases hq with ⟨_,⟨hb,hbj⟩,_,hsy⟩
      change a^2*x = b^2*y at he
      have hg := square_decomposition_unique a b x y ha.ne_zero hb.ne_zero hsy he
      have hg' := square_decomposition_unique b a y x hb.ne_zero ha.ne_zero hsx he.symm
      rw [gcd_comm,hg] at hg'
      subst b
      have ex := mul_left_cancel₀ (pow_ne_zero 2 ha.ne_zero) he
      subst y
      rw [← hai,← hbj]
    · intro p hp
      obtain ⟨hm,hn⟩ := mem_monics.mp hp
      obtain ⟨a,x,he,hx⟩ := exists_sq_mul_squarefree p
      have ha : a ≠ 0 := by
        intro h
        rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
        exact hm.ne_zero he.symm
      have hd : 2*a.natDegree + x.natDegree = n := by
        rw [← hn, ← he,natDegree_mul (pow_ne_zero _ ha) hx.ne_zero,natDegree_pow]
      refine ⟨⟨a.natDegree,a,x⟩,?_,he⟩
      simp only [s,mem_sigma,mem_product,sqSet,mem_filter,mem_monics,mem_range]
      exact ⟨by omega, ⟨monic_of_nonzero _ ha,trivial⟩,
        ⟨monic_of_nonzero _ hx.ne_zero, by omega⟩,hx⟩
  simpa only [s,card_sigma,card_product,count_monics] using he.symm

theorem square_count (n : ℕ) : (sqSet (n+2)).card = 2^(n+1) := by
  have h := square_convolution (n+2)
  rw [Nat.add_div_right n (by decide : 0 < 2),sum_range_succ'] at h
  simp only [pow_zero,mul_zero,Nat.sub_zero,one_mul,
    show ∀ i, n+2-2*(i+1) = n-2*i from fun i => by omega] at h
  have he : ∑ i ∈ range (n/2+1), 2^(i+1) * (sqSet (n-2*i)).card = 2*2^n := by
    rw [square_convolution n, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he,pow_add] at h
  rw [pow_succ]
  omega

theorem square_small (n : ℕ) (hn : n ≤ 1) : (sqSet n).card = 2^n := by
  have h := square_convolution n
  rw [show n/2 = 0 by omega] at h
  simpa using h.symm

end BinaryDensity
end AffineShiftedStrip
