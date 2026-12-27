module
public import CongruentNumbersAndThetaLifting.CongruentInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

variable {m k a b n : ℤ}

theorem extract_square (ha : 0 < a) (hc : IsCoprime a b)
    (h : IsSquare (a*b)) : ∃ r : ℤ, 0 < r ∧ a = r^2 := by
  obtain ⟨c,e⟩ := h
  obtain ⟨r,hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc)
    (show a*b=c^2 by rw [sq,e])
  rcases hr with e|e
  · refine ⟨|r|,abs_pos.mpr ?_,by rwa [sq_abs]⟩
    intro he; rw [he] at e; nlinarith
  · nlinarith

theorem square_mod_three {a : ℤ} (h : ∃ r : ℤ, 0 < r ∧ a = r^2) :
    a%3 = 0 ∨ a%3 = 1 := by
  obtain ⟨r,_,rfl⟩ := h
  rw [sq,Int.mul_emod]
  have : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  rcases this with h|h|h <;> rw [h] <;> decide

theorem square_mod_four {a : ℤ} (h : ∃ r : ℤ, 0 < r ∧ a = r^2) :
    a%4 = 0 ∨ a%4 = 1 := by
  obtain ⟨r,_,rfl⟩ := h
  rw [sq,Int.mul_emod]
  have : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> decide

theorem odd_pair (co : IsCoprime m k) (par : (m+k)%2=1) :
    IsCoprime (m+k) (m-k) := by
  have h₁ : IsCoprime (m+k) k := by simpa using co.add_mul_right_left 1
  have h₂ : IsCoprime (m+k) 2 := (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have h := (h₂.mul_right h₁).neg_right.add_mul_right_right 1
  convert h using 1
  ring

theorem factor_squares (hn : n=1 ∨ n=2 ∨ n=3) (hk : 0 < k) (hm : k < m)
    (co : IsCoprime m k) (par : (m+k)%2=1)
    (hs : IsSquare (n*m*k*(m+k)*(m-k))) :
    (∃ r : ℤ, 0 < r ∧ m = r^2) ∧ (∃ p : ℤ, 0 < p ∧ m+k = p^2) ∧
    (∃ q : ℤ, 0 < q ∧ m-k = q^2) := by
  have mp : IsCoprime m (m+k) := by simpa [add_comm] using co.add_mul_right_right 1
  have mm : IsCoprime m (m-k) := by
    simpa [sub_eq_add_neg,add_comm] using co.neg_right.add_mul_right_right 1
  have kp : IsCoprime k (m+k) := by simpa using co.symm.add_mul_right_right 1
  have km : IsCoprime k (m-k) := by
    simpa [sub_eq_add_neg] using co.symm.add_mul_right_right (-1)
  have pm := odd_pair co par
  have sm (h : IsCoprime m n) : ∃ r : ℤ, 0 < r ∧ m = r^2 := by
    apply extract_square (by omega) (((h.mul_right co).mul_right mp).mul_right mm)
    convert hs using 1
    ring
  have sk (h : IsCoprime k n) : ∃ r : ℤ, 0 < r ∧ k = r^2 := by
    apply extract_square hk (((h.mul_right co.symm).mul_right kp).mul_right km)
    convert hs using 1
    ring
  have sp (h : IsCoprime (m+k) n) : ∃ r : ℤ, 0 < r ∧ m+k = r^2 := by
    apply extract_square (by omega) (((h.mul_right mp.symm).mul_right kp.symm).mul_right pm)
    convert hs using 1
    ring
  have sd (h : IsCoprime (m-k) n) : ∃ r : ℤ, 0 < r ∧ m-k = r^2 := by
    apply extract_square (by omega) (((h.mul_right mm.symm).mul_right km.symm).mul_right pm.symm)
    convert hs using 1
    ring
  have split (h : n ∣ k) := And.intro (sm (co.of_isCoprime_of_dvd_right h))
    ⟨sp (kp.symm.of_isCoprime_of_dvd_right h), sd (km.symm.of_isCoprime_of_dvd_right h)⟩
      (b := (∃ p : ℤ, 0 < p ∧ m+k = p^2) ∧ (∃ q : ℤ, 0 < q ∧ m-k = q^2))
  rcases hn with rfl|rfl|rfl
  · exact split (one_dvd _)
  · apply split
    have h1 := square_mod_four (sp (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
    have h2 := square_mod_four (sd (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
    omega
  · by_cases h : 3 ∣ k
    · exact split h
    have h₀ : k%3 ≠ 0 := by omega
    have h₁ := square_mod_three (sk (Int.prime_three.coprime_iff_not_dvd.mpr h).symm)
    have h₂ : ¬ 3 ∣ m := by
      intro e
      have h₃ := square_mod_three (sd (Int.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm)
      omega
    have h₄ := square_mod_three (sm (Int.prime_three.coprime_iff_not_dvd.mpr h₂).symm)
    have h₅ := square_mod_three (sp (Int.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm)
    omega

#print axioms extract_square
#print axioms square_mod_three
#print axioms square_mod_four
#print axioms odd_pair
#print axioms factor_squares

end CongruentNumbersAndThetaLifting
