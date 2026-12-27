import K3TranscendentalBrauerAndZeroCycles.CasselsGuy
import K3TranscendentalBrauerAndZeroCycles.ResidueFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Cubic

open Polynomial

structure Closed where
  E : Residue
  x : E.K
  y : E.K
  z : E.K
  w : E.K
  unit : x = 1 ∨ y = 1 ∨ z = 1 ∨ w = 1
  equation : 5*x^3 + 9*y^3 + 10*z^3 + 12*w^3 = 0
  generates : Algebra.adjoin ℚ {x,y,z,w} = ⊤

def size (P : Closed) : ℕ := P.E.dim

def pencil : ℚ[X] := C 5 * X^3 + C 9

theorem irreducible_pencil : Irreducible pencil := by
  have h : pencil = C 5 * (X^3 - C (-9/5)) := by
    rw [mul_sub,← map_mul,show (5:ℚ)*(-9/5) = -9 by norm_num,map_neg,sub_neg_eq_add]
    rfl
  rw [h,irreducible_isUnit_mul (isUnit_C.mpr (by norm_num : IsUnit (5:ℚ)))]
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
  intro x hx
  have he := congrArg (padicValRat 3) hx
  have e₁ : padicValRat 3 (9:ℚ) = 2 := by
    rw [show (9:ℚ) = (↑(3:ℕ):ℚ)^2 by norm_num,padicValRat.pow,
      padicValRat.self Nat.prime_three.one_lt]
    norm_num
  have e₂ : padicValRat 3 (5:ℚ) = 0 := by
    rw [show (5:ℚ) = ↑(5:ℕ) by norm_num,padicValRat.of_nat]
    have h₅ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [multiplicity_primes (by decide : 3 ≠ 5),Nat.cast_zero]
  rw [padicValRat.pow,padicValRat.div (by norm_num) (by norm_num),padicValRat.neg,e₁,e₂] at he
  omega

theorem point_three :
    ∃ P : Closed, size P = 3 ∧ P.y = 1 ∧ P.z = 0 ∧ P.w = 0 ∧ 5*P.x^3+9 = 0 := by
  obtain ⟨E,u,h,hu,hg⟩ := residue_root irreducible_pencil
  rw [pencil,natDegree_add_C,natDegree_C_mul_X_pow _ _ (by norm_num)] at h
  have he : 5*u^3+9 = 0 := by simpa [pencil] using hu
  exact ⟨⟨E,u,1,0,0,Or.inr (Or.inl rfl),by simpa using he,generated_pair hg _ (by simp)⟩,
    h,rfl,rfl,rfl,he⟩

theorem degree_three : (∃ z, degree size z = 3) ∧ index size ∣ 3 := by
  obtain ⟨P,hP,_⟩ := point_three
  have hd := degree_point size P
  rw [hP] at hd
  have hi := index_dvd size P
  rw [hP] at hi
  exact ⟨⟨_,by simpa using hd⟩,hi⟩

theorem dichotomy : index size = 1 ∨ index size = 3 :=
  (Nat.dvd_prime Nat.prime_three).mp degree_three.2

theorem no_degree_one (P : Closed) : size P ≠ 1 := by
  intro h
  have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (show
    Module.finrank ℚ P.E.K = 1 from h)
  obtain ⟨a,ha⟩ := hb.2 P.x
  obtain ⟨b,hb'⟩ := hb.2 P.y
  obtain ⟨c,hc⟩ := hb.2 P.z
  obtain ⟨d,hd⟩ := hb.2 P.w
  apply cassels_empty
  refine ⟨a,b,c,d,hb.1 ?_,?_⟩
  · simp only [map_add,map_mul,map_pow,map_ofNat,map_zero,ha,hb',hc,hd,P.equation]
  · by_contra! hz
    have hu := P.unit
    simp [← ha,← hb',← hc,← hd,hz] at hu

end Cubic
end K3TranscendentalBrauerAndZeroCycles
end
