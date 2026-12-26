import Mathlib

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section

open Matrix MvPolynomial
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
local notation "K" => ZMod p

theorem singlePower (a : R) (i : K) (n : ℕ) :
    circulant (Pi.single i a) ^ n = circulant (Pi.single (n • i) (a^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,circulant_mul]
    congr 1
    funext t
    change (fun j => (Pi.single (n • i) (a^n) : K → R) (t-j)) ⬝ᵥ Pi.single i a = _
    rw [dotProduct_single,Pi.single_apply,Pi.single_apply,succ_nsmul]
    simp only [sub_eq_iff_eq_add]
    split <;> simp [pow_succ]

theorem powerSum [CharP R p] (v : K → R) (s : Finset K) :
    (∑ i ∈ s, circulant (Pi.single i (v i))) ^ p =
      ∑ i ∈ s, (v i)^p • (1 : Matrix K K R) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (NeZero.ne p)]
  | insert i s hi ih =>
    have h : Commute (circulant (Pi.single i (v i))) (∑ j ∈ s, circulant (Pi.single j (v j))) :=
      Commute.sum_right _ _ _ fun _ _ => circulant_mul_comm _ _
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_pow_char_of_commute p h,ih,singlePower,
      nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    congr 1
    ext j k
    simp [circulant_apply,Pi.single_apply,sub_eq_zero,Matrix.one_apply]

theorem normFrobenius [CharP R p] [IsReduced R] (v : K → R) :
    (circulant v).det = (∑ i, v i)^p := by
  have split : circulant v = ∑ i, circulant (Pi.single i (v i)) := by
    ext j k
    simp [Matrix.sum_apply,circulant_apply,Pi.single_apply]
  apply frobenius_inj R p
  change (circulant v).det ^ p = ((∑ i, v i)^p)^p
  rw [← Matrix.det_pow,split,powerSum,← Finset.sum_smul,← sum_pow_char,
    Matrix.det_smul,Matrix.det_one,mul_one,ZMod.card]

variable {σ : Type*}
theorem squarefreeNorm (v : K → MvPolynomial σ ℤ) (nil : ∀ i, constantCoeff (v i) = 0)
    (d : σ →₀ ℕ) (hd : ∀ i, d i ≤ 1) :
    (p : ℤ) ∣ (circulant v).det.coeff d := by
  let φ := MvPolynomial.map (Int.castRingHom K) (σ:=σ)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom K _ = 0
  rw [← coeff_map]
  change (φ (circulant v).det).coeff d = 0
  rw [RingHom.map_det,RingHom.mapMatrix_apply,map_circulant,normFrobenius]
  by_cases h : d = 0
  · subst d
    rw [← constantCoeff_eq,map_pow,map_sum]
    have hz (i : K) : constantCoeff (φ (v i)) = 0 := by
      rw [constantCoeff_eq]
      unfold φ
      rw [coeff_map,← constantCoeff_eq,nil,map_zero]
    simp [hz,NeZero.ne p]
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! e
    exact h (Finsupp.ext e)
  rw [← expand_zmod]
  apply coeff_expand_of_not_dvd _ (i:=i)
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) (lt_of_le_of_lt (hd _) (Fact.out : p.Prime).one_lt)

theorem squarefreeSquare (v : K → MvPolynomial σ ℤ) (nil : ∀ i, constantCoeff (v i) = 0)
    (d : σ →₀ ℕ) (hd : ∀ i, d i ≤ 1) :
    (p : ℤ)^2 ∣ ((circulant v).det^2).coeff d := by
  classical
  rw [sq,sq,coeff_mul]
  apply Finset.dvd_sum
  intro u hu
  have e (i : σ) : u.1 i + u.2 i ≤ 1 := by
    rw [← Finsupp.add_apply,Finset.HasAntidiagonal.mem_antidiagonal.mp hu]
    exact hd _
  exact mul_dvd_mul (squarefreeNorm v nil _ (fun i => (Nat.le_add_right _ _).trans (e i)))
    (squarefreeNorm v nil _ (fun i => (Nat.le_add_left _ _).trans (e i)))

abbrev Index (p : ℕ) := Fin 4 × ZMod p
def detEntry (i : K) : MvPolynomial (Index p) ℤ :=
  ∑ j : K, (X (0,j)*X (3,i-j) - X (1,j)*X (2,i-j))

def allOnce (p : ℕ) [Fact p.Prime] : Index p →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem fixedCorner (p : ℕ) [Fact p.Prime] :
    (p : ℤ)^6 ∣ -8*(p : ℤ)^4 * ((circulant (detEntry (p:=p))).det^2).coeff (allOnce p) := by
  have h := squarefreeSquare (detEntry (p:=p)) (by intro i; simp [detEntry]) (allOnce p)
    (by intro i; simp [allOnce])
  rw [show (p:ℤ)^6 = (p:ℤ)^4 * (p:ℤ)^2 by ring]
  exact mul_dvd_mul (dvd_mul_left _ _) h

end
end GraphMatroidApex
