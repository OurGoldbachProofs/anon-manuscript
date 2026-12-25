import Casteljau
import Bernstein
import Machin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace LaguerreCert
open CertData Bernstein Real

theorem aPos (x : ℝ) (h : 0 ≤ x) : 0 < ev x posA :=
  compactified (Cover.split 0 1 chartA0
    (Cover.split 1 3 chartA1
    (Cover.split 3 7 chartA2
    (Cover.split 7 15 chartA3
    (Cover.split 15 31 chartA4
    (Cover.last 31 chartA5)))))) x (by simpa)

theorem bPos (x : ℝ) (h : 0 ≤ x) : 0 < ev x posB :=
  compactified (Cover.split 0 1 chartB0
    (Cover.split 1 3 chartB1
    (Cover.split 3 7 chartB2
    (Cover.split 7 15 chartB3
    (Cover.last 15 chartB4))))) x (by simpa)

theorem residual (p : Pol) (x : ℝ) (h : 0 < ev x p) :
    0 ≤ ev x (mulP (mulP root root) p) := by
  rw [Bernstein.mul, Bernstein.mul]
  exact mul_nonneg (mul_self_nonneg _) h.le

theorem mass_real : 0 < (mass : ℝ) := by exact_mod_cast massPos

noncomputable def P (x : ℝ) : ℝ := ev x (series 1 0 weights) / mass
noncomputable def Q (x : ℝ) : ℝ := ev x (series (-1) 0 weights) / mass
noncomputable def A (x : ℝ) : ℝ := (x^3+3*x^2+6*x+6)/x^4
noncomputable def CF (x : ℝ) : ℝ :=
  ev x (fractionSeq [0] [1] 32) / ev x (fractionSeq [1] [2,1] 32)

theorem primal (x : ℝ) (hx : 0 < x) : P x ≤ A x := by
  have h := residual posA x (aPos x hx.le)
  have he : left = mulP (mulP root root) posA := eq_of_beq leftOK
  rw [← he, left, Bernstein.add, Bernstein.scale, Bernstein.scale, Bernstein.mul] at h
  simp only [ev, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] at h
  rw [P, A, (show series 1 0 weights = rawP from eq_of_beq pOK)]
  rw [div_le_div_iff₀ mass_real (by positivity)]
  linarith only [h]

theorem dual (x : ℝ) (hx : 0 < x) : 0 ≤ CF x + Q x := by
  have h := residual posB x (bPos x hx.le)
  have he : right = mulP (mulP root root) posB := eq_of_beq rightOK
  rw [← he, right, Bernstein.add, Bernstein.scale, Bernstein.mul] at h
  have hd := green_pos x hx.le den denGreen
  have hm := mass_real
  rw [Q, CF, (show series (-1) 0 weights = rawQ from eq_of_beq qOK),
      (show fractionSeq [0] [1] 32 = num from eq_of_beq numOK),
      (show fractionSeq [1] [2,1] 32 = den from eq_of_beq denOK)]
  field_simp
  linarith only [h]

theorem origin (u : Pol) : ev 0 u = (u.headD 0 : ℤ) := by
  cases u <;> simp [ev]

theorem gain : (9252181822753727 : ℝ)/10000000000000000 < 3/4 + Q 0 - P 0 := by
  have hi : 9252181822753727 * (4 * (mass : ℝ)) < 10000000000000000 * (gap : ℝ) := by
    exact_mod_cast gapOK
  rw [gap] at hi
  push_cast at hi
  rw [Q, P, (show series 1 0 weights = rawP from eq_of_beq pOK),
    (show series (-1) 0 weights = rawQ from eq_of_beq qOK), origin, origin]
  have hm := mass_real
  field_simp
  linarith only [hi]

theorem certificate :
    (∀ x : ℝ, 0 < x → P x ≤ A x ∧ 0 ≤ CF x + Q x) ∧
    (15020777023 : ℝ)/1000000000 < π^4 * (3/4 + Q 0 - P 0)/6 := by
  refine ⟨fun x hx => ⟨primal x hx, dual x hx⟩, ?_⟩
  have hp := Machin.pi_bounds.1
  calc
    _ < ((314159265358 : ℝ)/100000000000)^4 * (9252181822753727/10000000000000000)/6 := by norm_num
    _ ≤ _ := by
      have hg := gain.le
      have : 0 ≤ 3/4 + Q 0 - P 0 := by linarith only [hg]
      gcongr

-- Mellin split, Gauss rule and the one Poisson identity are mathematical inputs.
theorem energy {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ) (D : ℝ → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hd : ∀ t, 0 < t → CF t ≤ D t)
    (E a b p q : ℝ)
    (ha : HasSum (fun i => exp (-x i)*A (x i)) a)
    (hb : HasSum (fun j => exp (-y j)*D (y j)) b)
    (hp : HasSum (fun i => exp (-x i)*P (x i)) p)
    (hq : HasSum (fun j => exp (-y j)*Q (y j)) q)
    (hM : E = π^4*(3/4+a+b)/6) (hP : P 0 + p = Q 0 + q) :
    π^4 * (3/4 + Q 0 - P 0)/6 ≤ E := by
  have pa : p ≤ a := hasSum_le (fun i =>
    mul_le_mul_of_nonneg_left (primal _ (hx i)) (exp_pos _).le) hp ha
  have qb : -q ≤ b := hasSum_le (fun j => by
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [hd _ (hy j), dual _ (hy j)]) hq.neg hb
  rw [hM]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [pa,qb,hP]) (by positivity)) (by norm_num)

theorem m6 (S : Set ℝ) (hne : S.Nonempty)
    (hs : ∀ E ∈ S, ∃ (x y : ℕ → ℝ) (D : ℝ → ℝ) (a b p q : ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ (∀ t, 0 < t → CF t ≤ D t) ∧
      HasSum (fun i => exp (-x i)*A (x i)) a ∧
      HasSum (fun i => exp (-y i)*D (y i)) b ∧
      HasSum (fun i => exp (-x i)*P (x i)) p ∧
      HasSum (fun i => exp (-y i)*Q (y i)) q ∧
      E = π^4*(3/4+a+b)/6 ∧ P 0 + p = Q 0 + q) :
    (15020777023 : ℝ)/1000000000 < sInf S := by
  apply lt_of_lt_of_le certificate.2
  apply le_csInf hne
  intro E hE
  obtain ⟨x,y,D,a,b,p,q,hx,hy,hd,ha,hb,hp,hq,hm,he⟩ := hs E hE
  exact energy x y D hx hy hd E a b p q ha hb hp hq hm he

-- Tenth powers of the two thresholds, including the common positive factor K.
theorem torsion (K m t : ℝ) (hK : 0 < K) (ht : 2 ≤ t)
    (hm : 0 < m) (hu : m ≤ 15293571/1000000) :
    K / (t^2 * (15020777023/1000000000)^6) < K / m^6 := by
  have ht' : 0 < t := by linarith
  apply div_lt_div_of_pos_left hK (by positivity)
  calc
    m^6 ≤ (15293571/1000000 : ℝ)^6 := by gcongr
    _ < (2 : ℝ)^2 * (15020777023/1000000000)^6 := by norm_num
    _ ≤ _ := by gcongr

end LaguerreCert

#print axioms LaguerreCert.aPos
#print axioms LaguerreCert.bPos
#print axioms LaguerreCert.residual
#print axioms LaguerreCert.mass_real
#print axioms LaguerreCert.primal
#print axioms LaguerreCert.dual
#print axioms LaguerreCert.origin
#print axioms LaguerreCert.gain
#print axioms LaguerreCert.certificate
#print axioms LaguerreCert.energy
#print axioms LaguerreCert.m6
#print axioms LaguerreCert.torsion
