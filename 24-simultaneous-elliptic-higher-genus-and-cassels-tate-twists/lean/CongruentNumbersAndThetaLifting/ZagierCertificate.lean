module
public import CongruentNumbersAndThetaLifting.TriangleCatalogue
public import CongruentNumbersAndThetaLifting.TriangleHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

def zagierA : ℚ := 6803298487826435051217540 / 4113405192277161493_83203
def zagierB : ℚ := 4113405192277161493_83203 / 21666555693714761309610
def zagierC : ℚ :=
  224403517704336969924557513090674863160948472041 /
  8912332268928859588025535178967163570016480830
def zagierX : ℚ := 95732359354501581258364453 / 277487787329244632169121
def zagierY : ℚ :=
  834062764128948944072857085701103222940 / 146172545791721526568155259438196081

theorem zagier_exact :
    0 < zagierA ∧ 0 < zagierB ∧ 0 < zagierC ∧
    zagierA^2+zagierB^2=zagierC^2 ∧ zagierA*zagierB=2*157 ∧
    zagierX = 157*(zagierA+zagierC)/zagierB ∧
    zagierY = 2*157^2*(zagierA+zagierC)/zagierB^2 ∧
    0 < zagierY ∧ OnCubic 157 0 zagierX zagierY := by
  norm_num [zagierA,zagierB,zagierC,zagierX,zagierY,OnCubic]

theorem zagier_height :
    10^47 ≤ heightQ zagierC ∧ heightQ zagierC < 10^48 ∧
    10^45 ≤ zagierC.den ∧ zagierC.den < 10^46 := by
  decide +kernel

theorem zagier_infinite :
    ∃ h : (curve 157 0).Nonsingular zagierX zagierY,
      ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some zagierX zagierY h) := by
  obtain ⟨_,_,_,_,_,_,_,hp,e⟩ := zagier_exact
  exact ⟨regular e hp.ne',fun h => hp.ne' ((right_torsion (by norm_num) _).mp h)⟩

theorem even_sign_examples :
    (Squarefree (34:ℕ) ∧ 34%8=2 ∧ Congruent 34) ∧
    (Squarefree (41:ℕ) ∧ 41%8=1 ∧ Congruent 41) ∧
    (Squarefree (65:ℕ) ∧ 65%8=1 ∧ Congruent 65) ∧
    (Squarefree (219:ℕ) ∧ 219%8=3 ∧ Congruent 219) := by
  exact ⟨⟨by decide +kernel, rfl, triangle_34⟩,⟨by decide +kernel,rfl,triangle_41⟩,
    ⟨by decide +kernel,rfl,triangle_65⟩,⟨by decide +kernel,rfl,triangle_219⟩⟩

/-- A primitive Euclidean parameter pair for 157 cannot have small sum.
This exclusion does not rely on knowledge of a generator. -/
theorem parameter_floor {m k g : ℕ} (hk : 0 < k) (hm : k < m)
    (ha : m*k*(m-k)*(m+k) = 157*g^2) : 157 ≤ m+k := by
  have hp : Nat.Prime 157 := by norm_num
  have h : 157 ∣ m*k*(m-k)*(m+k) := by rw [ha]; exact dvd_mul_right _ _
  simp only [hp.dvd_mul] at h
  rcases h with ((h|h)|h)|h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd hk h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · exact Nat.le_of_dvd (by omega) h

theorem scale_floor {m k g : ℕ} (hk : 0 < k) (hm : k < m)
    (ha : m*k*(m-k)*(m+k) = 157*g^2) : 56 ≤ g := by
  have h := parameter_floor hk hm ha
  have b : 79 ≤ m := by omega
  have e : 78 ≤ k*(m-k) := by
    have t : k+(m-k)=m := by omega
    have mul_floor (a b : ℕ) (ha' : 0 < a) (hb' : 0 < b) : a+b ≤ a*b+1 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha'.ne'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
      nlinarith
    have := mul_floor k (m-k) hk (by omega)
    omega
  have f : 79*78*157 ≤ 157*g^2 := by
    rw [← ha,mul_assoc m k]
    exact Nat.mul_le_mul (Nat.mul_le_mul b e) h
  by_contra! he
  nlinarith

theorem normalized_size :
    heightQ (zagierX / 157) = 609760250665615167250729 := by decide +kernel

theorem small_generator_test {u : ℕ}
    (h : u^27 ≤ 4^10 * heightQ (zagierX / 157)^3) : u < 1024 := by
  rw [normalized_size] at h
  by_contra! e
  exact (by decide +kernel : 4^10 * (609760250665615167250729:ℕ)^3 < 1024^27).not_ge
    ((Nat.pow_le_pow_left e 27).trans h)

theorem large_multiple_test {c : ℚ}
    (h : heightQ (zagierX / 157)^48 ≤ 4^17 * (4*157*heightQ c^2)^3) :
    10^180 < heightQ c := by
  rw [normalized_size] at h
  by_contra! e
  have a : 4^17 * (4*157*((10:ℕ)^180)^2)^3 < 609760250665615167250729^48 := by
    decide +kernel
  exact a.not_ge (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2)) 3)))

#print axioms normalized_size
#print axioms small_generator_test
#print axioms large_multiple_test
#print axioms zagier_exact
#print axioms zagier_height
#print axioms zagier_infinite
#print axioms even_sign_examples
#print axioms parameter_floor
#print axioms scale_floor

end CongruentNumbersAndThetaLifting
