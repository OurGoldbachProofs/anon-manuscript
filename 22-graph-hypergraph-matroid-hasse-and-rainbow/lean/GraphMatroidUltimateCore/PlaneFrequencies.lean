import GraphMatroidUltimateCore.PlaneValues

namespace GraphMatroidUltimate
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def planeFrequency (A B C u v t : K) : ℤ :=
  Nat.card {r : K × K // planeValue A B C r.1 r.2 / 2 + u*r.1 + v*r.2 = t}

theorem planeFrequencySum (A B C u v t : K) : planeFrequency A B C u v t =
    ∑ y, ∑ x, planeI (planeValue A B C x y / 2 + u*x + v*y = t) := by
  unfold planeFrequency
  rw [planeI_card,Fintype.sum_prod_type,sum_comm]

theorem planeFrequencies (hp : 3 ≤ p) (A B C u v : K) (hd : A*C-B^2 ≠ 0) :
    ∃ t₀ : K, ∀ t : K, planeFrequency A B C u v t =
      p-planeE (A*C-B^2)+p*planeE (A*C-B^2)*planeI (t=t₀) := by
  let D := A*C-B^2
  let d := (C*u-B*v)/D
  let f := (A*v-B*u)/D
  have hn := GraphMatroidFrontier.twoUnit hp
  have hd' : D ≠ 0 := hd
  have du : A*d+B*f = u := by
    unfold d f
    field_simp
    unfold D
    ring
  have fv : B*d+C*f = v := by
    unfold d f
    field_simp
    unfold D
    ring
  refine ⟨-planeValue A B C d f / 2, fun t => ?_⟩
  let s := 2*t+planeValue A B C d f
  have zero : s=0 ↔ t= -planeValue A B C d f / 2 := by
    unfold s
    rw [eq_div_iff hn,mul_comm t,eq_neg_iff_add_eq_zero]
  have eq (x y : K) : planeValue A B C x y / 2 + u*x + v*y = t ↔
      planeValue A B C (x+d) (y+f) = s := by
    rw [← mul_right_inj' hn,← sub_eq_zero (a:=2*(planeValue A B C x y / 2 + u*x + v*y)),
      ← sub_eq_zero (a:=planeValue A B C (x+d) (y+f))]
    have h : 2*(planeValue A B C x y / 2 + u*x + v*y)-2*t =
        planeValue A B C (x+d) (y+f)-s := by
      rw [mul_add,mul_add,mul_div_cancel₀ _ hn]
      unfold s planeValue
      linear_combination -2*x * du - 2*y * fv
    rw [h]
  rw [planeFrequencySum,← zero,← planeValueCount hp A B C s hd]
  simp only [eq]
  rw [← Equiv.sum_comp (Equiv.addRight f)
    (fun y => ∑ x, planeI (planeValue A B C x y=s))]
  apply sum_congr rfl
  intro y _
  exact Equiv.sum_comp (Equiv.addRight d) (fun x => planeI (planeValue A B C x (y+f)=s))

theorem planeLinearMultiple (a : K) (b : K → K) :
    (p:ℤ) ∣ ∑ x, ∑ y, planeI (a*y+b x=0) := by
  simp only [planeLin,sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem planeSingularFrequencies (hp : 3 ≤ p) (A B C u v t : K) (hd : A*C-B^2 = 0) :
    (p:ℤ) ∣ planeFrequency A B C u v t := by
  rw [planeFrequencySum]
  by_cases ha : A = 0
  · subst A
    have hb : B = 0 := by simpa using hd
    subst B
    have h (x y : K) : planeValue 0 0 C x y / 2 + u*x + v*y = t ↔
        u*x+(C*y^2/2+v*y-t)=0 := by
      rw [← sub_eq_zero (a:=planeValue 0 0 C x y / 2 + u*x + v*y)]
      unfold planeValue
      ring_nf
    simp only [h]
    exact planeLinearMultiple u (fun y => C*y^2/2+v*y-t)
  have hn := GraphMatroidFrontier.twoUnit hp
  let a := 2*(A*v-B*u)
  let b (z : K) := z^2 + 2*u*z - 2*A*t
  have h (x y : K) : planeValue A B C x y / 2 + u*x + v*y = t ↔
      a*y+b (A*x+B*y)=0 := by
    rw [← mul_right_inj' (mul_ne_zero ha hn),← sub_eq_zero (a:=A*2*(_ : K))]
    have e : A*2*(planeValue A B C x y / 2 + u*x + v*y) - A*2*t = a*y+b (A*x+B*y) := by
      rw [mul_assoc A 2, mul_add 2, mul_add 2,mul_div_cancel₀ _ hn]
      unfold a b planeValue
      linear_combination y^2 * hd
    rw [e]
  have r (y : K) : (∑ x, planeI (planeValue A B C x y / 2 + u*x + v*y = t)) =
      ∑ z, planeI (a*y+b z=0) := by
    simp only [h]
    exact Equiv.sum_comp ((Equiv.mulLeft₀ A ha).trans (Equiv.addRight (B*y)))
      (fun z => planeI (a*y+b z=0))
  simp only [r]
  rw [sum_comm]
  exact planeLinearMultiple a b

end
end GraphMatroidUltimate
