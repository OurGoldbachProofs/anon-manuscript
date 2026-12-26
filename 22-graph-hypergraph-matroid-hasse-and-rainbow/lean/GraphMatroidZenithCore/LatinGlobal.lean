import GraphMatroidZenithCore.LatinNormalize
import GraphMatroidZenithCore.LatinMultiple
import GraphMatroidZenithCore.Reduced

/-! Global divisibility of the all-one coefficient and the signed reduced count. -/

noncomputable section
namespace GraphMatroidZenith
open Finset Matrix MvPolynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def latinA (n : ℕ) := latinPower ℤ n (latinJ (Fin n))

def latinD (n : ℕ) (a : Fin n) := (-1 : ℤ)^n.choose 2 * latinSigned a

theorem latinA_reindex (n : ℕ) (e : ι ≃ κ) :
    latinPower ℤ n (latinJ ι) = latinPower ℤ n (latinJ κ) := by
  let f := Equiv.prodCongr e e
  have hj : Finsupp.mapDomain f (latinJ ι) = latinJ κ := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext x
    simp [Finsupp.equivMapDomain_apply,latinJ_apply]
  have hx : (rename (R := ℤ) f).mapMatrix (latinX ι ℤ) = (latinX κ ℤ).submatrix e e := by
    ext i j : 1
    exact rename_X _ _
  unfold latinPower
  rw [← coeff_rename_mapDomain f f.injective, hj, map_pow, AlgHom.map_det, hx,
    Matrix.det_submatrix_equiv_self]

theorem latinReduced_identity {n : ℕ} (hn : Even n) (a : Fin n) :
    (n.factorial : ℤ) * ((n-1).factorial : ℤ) * latinD n a =
      (-1 : ℤ)^n.choose 2 * latinA n := by
  have h := latinNormalization a (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h
  rw [latinD,latinA,h]
  ring

variable {p k m : ℕ}

theorem latinA_odd {n : ℕ} (hn : Odd n) (h : 2 ≤ n) : latinA n = 0 := by
  by_contra hne
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne (Fin n)
  exact hab (latinPower_distinct hn hne a (mem_univ _) b (mem_univ _)
    (fun _ => by rw [latinJ_apply,latinJ_apply]))

theorem latinLongPower (hk : k < p) (hk' : 2 ≤ k) (hp : p.Prime) (hp' : 5 ≤ p)
    (hm : m < p) (hm' : 0 < m) :
    (p : ℤ)^(3*k+k/2) ∣ latinA (k*p+m) := by
  have : Fact p.Prime := ⟨hp⟩
  let ι := LatinIndex p k m
  have hn : Fintype.card ι = k*p+m := latinIndex_card
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin (k*p+m)) = Fintype.card ι by
    rw [Fintype.card_fin,hn])
  have hodd : Odd (k*p+m) → (p : ℤ)^(3*k+k/2) ∣ latinA (k*p+m) := by
    intro ho
    rw [latinA_odd ho (by nlinarith)]
    exact dvd_zero _
  by_cases hm₁ : m = 1 → 3 ≤ k
  case neg =>
    push Not at hm₁
    apply hodd
    rw [show k = 2 by omega,hm₁.1,Nat.odd_add_one,Nat.not_odd_iff_even]
    exact even_two_mul _
  rw [latinA,latinA_reindex _ e]
  have hc : IsCoprime (p : ℤ) (Fintype.card ι : ℤ) := by
    rw [hn]
    apply Nat.Coprime.isCoprime
    rw [hp.coprime_iff_not_dvd,Nat.dvd_add_right (dvd_mul_left p k)]
    exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hm
  apply (hc.pow (n := k)).dvd_of_dvd_mul_left
  exact latinMultiple hp' hk hk' hm hm' hm₁

theorem latinLongBlocks (hk : k < p) (hk' : 2 ≤ k) (hp : p.Prime) (hp' : 5 ≤ p)
    (hm : m < p) (hm' : 0 < m) :
    (p : ℤ)^(3*k+1) ∣ latinA (k*p+m) :=
  dvd_trans (pow_dvd_pow _ (by omega)) (latinLongPower hk hk' hp hp' hm hm')

theorem latinReducedPower (hp : p.Prime) (hp' : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k)
    (hm : m < p) (hm' : 0 < m) (hn : Even (k*p+m)) (a : Fin (k*p+m)) :
    (p : ℤ)^(k+k/2) ∣ latinD (k*p+m) a := by
  apply (reducedDigits hp hk hm' hm rfl (latinReduced_identity hn a) _).mp
  rw [show 2*k+(k+k/2) = 3*k+k/2 by omega]
  exact latinLongPower hk hk' hp hp' hm hm'

theorem latinReduced_global (hp : p.Prime) (hp' : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k)
    (hm : m < p) (hm' : 0 < m) (hn : Even (k*p+m)) (a : Fin (k*p+m)) :
    (p : ℤ)^(k+1) ∣ latinD (k*p+m) a :=
  dvd_trans (pow_dvd_pow _ (by omega)) (latinReducedPower hp hp' hk hk' hm hm' hn a)

theorem latinTwoBlocks (hp : p.Prime) (hp' : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m) :
    (p : ℤ)^7 ∣ latinA (2*p+m) :=
  latinLongBlocks (k := 2) (by omega) (by decide) hp hp' hm (by omega)

theorem latinReduced_three (hp : p.Prime) (hp' : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (hm₂ : Even m) (a : Fin (2*p+m)) : (p : ℤ)^3 ∣ latinD (2*p+m) a := by
  have he : Even (2*p+m) := (even_two_mul p).add hm₂
  exact reducedDivide (k := 2) (m := m) (latinTwoBlocks hp hp' hm hm') hp
    (by omega) (by omega) hm rfl (latinReduced_identity he a)

theorem latinReduced_twoMore (hp : p.Prime) (hp' : 5 ≤ p) (a : Fin (2*p+2)) :
    (p : ℤ)^3 ∣ latinD (2*p+2) a :=
  latinReduced_three hp hp' (by omega) (by omega) even_two a

end GraphMatroidZenith
