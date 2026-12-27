import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def rad (n : ℕ) := n.primeFactors.prod id

def Supported (D n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ∣ D

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem support_rad {D p : ℕ} (hD : 0 < D) (hp : p.Prime) (h : p ∣ D) : p ∣ rad D :=
  Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,h,hD.ne'⟩)

theorem rad_dvd_of_support {n D : ℕ} (hD : 0 < D) (hs : Supported D n) : rad n ∣ D := by
  have h : n.primeFactors ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h₁, hs p h₁ h₂, hD.ne'⟩
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id h) (Nat.prod_primeFactors_dvd D)

theorem prime_in_product {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ s.prod f) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    obtain ⟨j,hj,hpj⟩ := ih h
    exact ⟨j, Finset.mem_insert_of_mem hj, hpj⟩

theorem strip_radical {k D : ℕ} (hD : 0 < D) (x y : Fin k → ℕ)
    (hs : ∀ i, Supported D (x i * y i)) (hne : ∀ i, x i ≠ y i) :
    rad (∏ i, x i * y i * Nat.dist (x i) (y i)) *
      (∏ i, Nat.gcd (Nat.dist (x i) (y i)) D) ≤
      rad D * ∏ i, max (x i) (y i) := by
  let a := fun i => Nat.dist (x i) (y i)
  let g := fun i => Nat.gcd (a i) D
  let b := fun i => a i / g i
  have hbg : ∀ i, b i * g i = a i := fun i => Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : ∀ i, 0 < b i := by
    intro i
    exact Nat.pos_of_ne_zero fun h => (Nat.dist_pos_of_ne (hne i)).ne' (by
      change a i = 0
      rw [← hbg i, h, zero_mul])
  have hu : 0 < rad D * ∏ i, b i := Nat.mul_pos (rad_pos _) (Finset.prod_pos fun i _ => hb i)
  have hd : rad (∏ i, x i * y i * a i) ∣ rad D * ∏ i, b i := by
    apply rad_dvd_of_support hu
    intro p hp he
    obtain ⟨i,hi,hpi⟩ := prime_in_product _ _ hp he
    rcases hp.dvd_mul.mp hpi with h | h
    · exact dvd_mul_of_dvd_left (support_rad hD hp (hs i p hp h)) _
    rw [← hbg i, hp.dvd_mul] at h
    rcases h with h | h
    · exact dvd_mul_of_dvd_right (dvd_trans h (Finset.dvd_prod_of_mem b hi)) _
    exact dvd_mul_of_dvd_left (support_rad hD hp (dvd_trans h (Nat.gcd_dvd_right _ _))) _
  apply (Nat.mul_le_mul_right (∏ i, g i) (Nat.le_of_dvd hu hd)).trans
  rw [Nat.mul_assoc, ← Finset.prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  intro i _
  rw [hbg]
  unfold a Nat.dist
  omega

theorem grid_bound {k : ℕ} {P : MvPolynomial (Fin k) ℚ} (hp : P ≠ 0) (S : Finset ℚ)
    (hv : ∀ u : Fin k → ℚ, (∀ i, u i ∈ S) → MvPolynomial.eval u P = 0) :
    S.card ≤ P.totalDegree := by
  by_contra! h
  exact hp (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => lt_of_le_of_lt (P.degreeOf_le_totalDegree i) h) hv)

theorem strict_prod {k : ℕ} (hk : 0 < k) (a b : Fin k → ℕ) (h : ∀ i, a i < b i) :
    (∏ i, a i) < ∏ i, b i := by
  let i : Fin k := ⟨0,hk⟩
  have hi : i ∈ Finset.univ := Finset.mem_univ i
  rw [← Finset.mul_prod_erase _ a hi, ← Finset.mul_prod_erase _ b hi]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun j _ => (h j).le)))
    (Nat.mul_lt_mul_of_pos_right (h i) (Finset.prod_pos fun j _ => Nat.zero_lt_of_lt (h j)))

theorem joint_contradiction {k R G H D : ℕ} (hk : 0 < k) (hH : 0 < H)
    (hv : H^(k-1) ≤ R^k) (hs : R * G ≤ D * H) (hb : D^k * H < G^k) : False := by
  have h := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos hH (n := k-1))
  have h₁ := lt_of_lt_of_le h (Nat.mul_le_mul_right _ hv)
  rw [← mul_pow] at h₁
  have h₂ : H ^ (k-1) * (D^k * H) = (D*H)^k := by
    rw [mul_pow, show H^k = H^(k-1)*H from by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring
  rw [h₂] at h₁
  exact (not_lt_of_ge (Nat.pow_le_pow_left hs k)) h₁

end IntegerSumProductAdelicSystems
