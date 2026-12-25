import TwistCompatibility.Elliptic.Mixed.Examples

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian

open QuadraticAlgebra

theorem i_nonsquare : ¬ IsSquare i := by
  rw [isSquare_iff_exists_sq]
  rintro ⟨z,hz⟩
  have he : κ 0 = (1-i)^2 := by ext <;> norm_num [κ,i,sq]
  apply i_impossible 0 0 (by norm_num) (i*z*(1-i))
  rw [he,mul_pow,mul_pow,← hz,i_squared]
  calc
    _ = -(i^2)*(1-i)^2 := by rw [i_squared]; ring
    _ = _ := by ring

theorem infinity_class (a : V) : IsSquare (rep a) ↔ a = 0 := by
  constructor
  · intro h
    have ht := (rational_iff a).mp (by
      obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
      exact ⟨1,z,by rw [hz,show (⟨((1:ℚ):ℚ_[2]),0⟩ : K) = 1 by ext <;> simp,one_mul]⟩)
    by_cases hs : a.1 = 0
    · exact Prod.ext hs ht
    exact (i_nonsquare (by simpa [rep,hs,ht] using h)).elim
  rintro rfl
  simp [rep]

def twistedLocal (d : ℚ_[2]) (a : V) : Prop :=
  IsSquare (rep a) ∨ ∃ (x y : ℚ_[2]) (u : K), y^2 = x^3 + 4*d^2*x ∧
    (⟨x,-2*d⟩ : K) = rep a * u^2

theorem reduce_twist (t : ℚ_[2]) (ht : t ≠ 0) (a : V) :
    twistedLocal (t^2) a ↔ realized a := by
  rw [twistedLocal,realized,infinity_class]
  apply or_congr_right
  constructor
  · rintro ⟨x,y,u,e,h⟩
    refine ⟨x/t^2,y/t^3,QuadraticAlgebra.C t⁻¹ * u,?_,?_⟩
    · field_simp
      linear_combination e
    rw [mul_pow,← QuadraticAlgebra.C_pow,mul_left_comm,← h]
    ext <;> simp only [κ,re_mul,im_mul,re_C,im_C] <;> field_simp <;> ring
  rintro ⟨x,y,u,e,h⟩
  refine ⟨t^2*x,t^3*y,QuadraticAlgebra.C t * u,?_,?_⟩
  · linear_combination t^6 * e
  rw [mul_pow,← QuadraticAlgebra.C_pow,mul_left_comm,← h]
  ext <;> simp only [κ,re_mul,im_mul,re_C,im_C] <;> ring

def archimedean (a : V) : Prop :=
  IsSquare ((if a.1 = 0 then 1 else Complex.I) * (if a.2 = 0 then 1 else 1+Complex.I))

theorem real_place (a : V) : archimedean a := by
  rw [archimedean,isSquare_iff_exists_sq]
  exact (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)).imp fun _ h => h.symm

theorem old_twist (q : ℕ) (hq : q % 24 = 17) (a : V) :
    (twistedLocal q a ∧ archimedean a) ↔ a ∈ B := by
  obtain ⟨t,ht⟩ := (old_class q hq).2.2.1
  have hn : t ≠ 0 := by
    intro h
    have h' : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact h' (by rw [← ht,h]; norm_num)
  rw [← ht,reduce_twist t hn, and_iff_left (real_place a),classify]

end TwistCompatibility.Elliptic.Mixed.Gaussian
