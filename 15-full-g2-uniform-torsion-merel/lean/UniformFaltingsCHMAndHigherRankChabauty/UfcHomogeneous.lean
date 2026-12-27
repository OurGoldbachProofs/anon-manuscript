import UniformFaltingsCHMAndHigherRankChabauty.UfcCover
import UniformFaltingsCHMAndHigherRankChabauty.UfcSquareClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial

noncomputable section

def binary {R : Type*} [CommRing R] (g : R[X]) (p q : R) :=
  MvPolynomial.eval ![p,q] (g.homogenize g.natDegree)

theorem clearing {R : Type*} [CommRing R] {K : Type*} [Field K]
    (φ : R →+* K) (g : R[X]) (p q : R) (hq : φ q ≠ 0) :
    φ (binary g p q) = (g.map φ).eval (φ p / φ q) * (φ q)^g.natDegree := by
  rw [binary, MvPolynomial.map_eval, ← homogenize_map, eval_homogenize
    (natDegree_map_le)]
  · rfl
  · exact hq

theorem binaryBezout {R : Type*} [CommRing R] (g h : R[X]) (p q : R)
    (hg : g.natDegree ≠ 0) :
    ∃ a b, binary g p q*a + binary h p q*b = g.resultant h * q^(g.natDegree+h.natDegree) := by
  obtain ⟨u,v,hu,hv,he⟩ := exists_mul_add_mul_eq_C_resultant g h le_rfl le_rfl (.inl hg)
  have ht := congrArg (fun f : R[X] => f.homogenize (g.natDegree+h.natDegree)) he
  rw [homogenize_add,homogenize_mul g u le_rfl (natDegree_le_of_degree_le hu.le),
    add_comm g.natDegree, homogenize_mul h v le_rfl (natDegree_le_of_degree_le hv.le),
    homogenize_C,add_comm h.natDegree] at ht
  have hm := congrArg (MvPolynomial.eval ![p,q]) ht
  rw [map_add,map_mul,map_mul,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X] at hm
  exact ⟨_,_,hm⟩

theorem atBoundary {R : Type*} [CommRing R] (g : R[X]) (p q : R)
    (hg : g.natDegree ≠ 0) :
    ∃ z, binary g p q = g.leadingCoeff*p^g.natDegree + q*z := by
  have hh : g.eraseLead.homogenize g.natDegree =
      g.eraseLead.homogenize (g.natDegree-1) * MvPolynomial.X 1 := by
    have ht := homogenize_mul g.eraseLead (1 : R[X]) (eraseLead_natDegree_le g)
      (show (1 : R[X]).natDegree ≤ 1 by simp)
    rw [mul_one,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hg),homogenize_one,pow_one] at ht
    exact ht
  have h := congrArg (fun f : R[X] => f.homogenize g.natDegree) g.eraseLead_add_C_mul_X_pow
  rw [homogenize_add,hh,homogenize_C_mul,homogenize_X_pow le_rfl,
    Nat.sub_self,pow_zero,mul_one] at h
  unfold binary
  rw [← h,map_add,map_mul,map_mul,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,MvPolynomial.eval_X,add_comm, mul_comm _ (![p,q] 1)]
  exact ⟨_,rfl⟩

theorem binaryConductor (g h : ℤ[X]) {p q d : ℤ} (hpq : IsCoprime p q)
    (hg : g.natDegree ≠ 0) (hd : Squarefree d)
    (hu : d ∣ binary g p q) (hv : d ∣ binary h p q) :
    d ∣ g.resultant h * g.leadingCoeff := by
  obtain ⟨a,b,ht⟩ := binaryBezout g h p q hg
  have h1 := dvd_add (hu.mul_right a) (hv.mul_right b)
  rw [ht] at h1
  let N := g.natDegree + h.natDegree
  have hn : N ≠ 0 := by unfold N; omega
  have h2 : d ∣ g.resultant h * q := by
    apply (hd.dvd_pow_iff_dvd hn).mp
    rw [mul_pow]
    exact h1.trans (mul_dvd_mul (dvd_pow_self _ hn) dvd_rfl)
  obtain ⟨t,hg'⟩ := atBoundary g p q hg
  obtain ⟨u,v,he⟩ := (hpq.pow_left : IsCoprime (p^g.natDegree) q)
  have h3 := dvd_sub ((hu.mul_left (g.resultant h)).mul_left u)
    (h2.mul_left (u*t-v*g.leadingCoeff))
  convert h3 using 1
  rw [hg']
  linear_combination -(g.resultant h*g.leadingCoeff) * he

def choices (g h : ℤ[X]) : Set ℤ := {d | Squarefree d ∧ d ∣ g.resultant h * g.leadingCoeff}

theorem choicesFinite {g h : ℤ[X]} (hr : g.resultant h ≠ 0) (hg : g.natDegree ≠ 0) :
    (choices g h).Finite :=
  integerChoices (mul_ne_zero hr (leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at hg)))

theorem rationalDescent {g h : ℤ[X]} (hg : g.natDegree ≠ 0)
    (hs : g.natDegree + h.natDegree = 6) {x y : ℚ}
    (he : y^2 = ((g*h).map (Int.castRingHom ℚ)).eval x) :
    ∃ d ∈ choices g h, ∃ u v : ℤ, binary g x.num x.den = d*u^2 ∧
      binary h x.num x.den = d*v^2 := by
  let φ := Int.castRingHom ℚ
  have hq : φ (x.den : ℤ) ≠ 0 := by simp [φ]
  have hw : ((binary g x.num x.den * binary h x.num x.den : ℤ) : ℚ) =
      (y * (x.den : ℚ)^3)^2 := by
    change φ _ = _
    rw [map_mul,clearing φ g _ _ hq, clearing φ h _ _ hq, mul_mul_mul_comm,
      ← pow_add, hs, mul_pow,he,Polynomial.map_mul, eval_mul]
    rw [← pow_mul]
    simp [φ,Rat.num_div_den]
  obtain ⟨Y,hY⟩ := integralSq hw
  obtain ⟨d,u,v,hd,hu,hv,_⟩ := commonTwist hY.symm
  exact ⟨d,⟨hd,binaryConductor g h (reduced x) hg hd ⟨_,hu⟩ ⟨_,hv⟩⟩,u,v,hu,hv⟩

end

end Ufc
