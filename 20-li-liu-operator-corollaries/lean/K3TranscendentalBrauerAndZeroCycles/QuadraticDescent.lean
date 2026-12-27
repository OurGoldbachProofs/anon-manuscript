import K3TranscendentalBrauerAndZeroCycles.CubicDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Cubic

open Polynomial

def diagonal {R : Type*} [CommRing R] (a b c d : R) :=
  5*a^3+9*b^3+10*c^3+12*d^3

theorem zero_vector {a b c d : ℚ} (h : diagonal a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_contra! hn
  apply cassels_empty
  exact ⟨a,b,c,d,h,by tauto⟩

theorem linear_coordinates {E : Residue} (B : PowerBasis ℚ E.K) (hd : B.dim = 2)
    (x : E.K) : ∃ a b : ℚ, algebraMap ℚ E.K a * B.gen + algebraMap ℚ E.K b = x ∧
      (x = 1 → a = 0 ∧ b = 1) := by
  by_cases hx : x = 1
  · exact ⟨0,1,by simp [hx],fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨f,hf,he⟩ := B.exists_eq_aeval x
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := f) (by omega)
  exact ⟨a,b,by simpa using he.symm,fun h => (hx h).elim⟩

theorem line_degree (a b c d e f g h : ℚ) (hn : diagonal a b c d ≠ 0) :
    (diagonal (C a * X + C e) (C b * X + C f)
      (C c * X + C g) (C d * X + C h)).natDegree = 3 := by
  let u := 15*a^2*e+27*b^2*f+30*c^2*g+36*d^2*h
  let v := 15*a*e^2+27*b*f^2+30*c*g^2+36*d*h^2
  have he : diagonal (C a * X + C e) (C b * X + C f) (C c * X + C g) (C d * X + C h) =
      C (diagonal a b c d) * X^3 + (C u * X^2 + C v * X + C (diagonal e f g h)) := by
    unfold diagonal u v
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [he,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ hn]
  rw [natDegree_C_mul_X_pow _ _ hn]
  exact lt_of_le_of_lt (show (C u * X^2 + C v * X + C (diagonal e f g h)).natDegree ≤ 2 by
    compute_degree) (by decide)

theorem residual_root {E : Residue} (B : PowerBasis ℚ E.K) (hd : B.dim = 2)
    (F : ℚ[X]) (hf : F.natDegree = 3) (he : aeval B.gen F = 0) :
    ∃ q : ℚ, F.eval q = 0 := by
  obtain ⟨G,hG⟩ := minpoly.dvd ℚ B.gen he
  have hn : F ≠ 0 := fun h => by simp [h] at hf
  rw [hG] at hn hf
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    B.natDegree_minpoly,hd] at hf
  obtain ⟨q,hq⟩ := exists_root_of_natDegree_eq_one (p := G) (by omega)
  exact ⟨q,by rw [hG,eval_mul,show G.eval q = 0 from hq,mul_zero]⟩

theorem no_degree_two (P : Closed) : size P ≠ 2 := by
  intro h
  let B := Field.powerBasisOfFiniteOfSeparable ℚ P.E.K
  have hd : B.dim = 2 := B.finrank.symm.trans h
  obtain ⟨a,e,ha,hx⟩ := linear_coordinates B hd P.x
  obtain ⟨b,f,hb,hy⟩ := linear_coordinates B hd P.y
  obtain ⟨c,g,hc,hz⟩ := linear_coordinates B hd P.z
  obtain ⟨d,j,hd',hw⟩ := linear_coordinates B hd P.w
  let F := diagonal (C a * X + C e) (C b * X + C f) (C c * X + C g) (C d * X + C j)
  have hf : aeval B.gen F = 0 := by
    simp only [F,diagonal,map_add,map_mul,map_pow,map_ofNat,aeval_C,aeval_X,ha,hb,hc,hd',
      P.equation]
  have root : ∃ q : ℚ, F.eval q = 0 := by
    by_cases hn : diagonal a b c d = 0
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := zero_vector hn
      have he : algebraMap ℚ P.E.K (diagonal e f g j) = 0 := by
        simpa only [F,diagonal,map_add,map_mul,map_pow,map_ofNat,aeval_C,map_zero,
          zero_mul,zero_add] using hf
      have hg := (algebraMap ℚ P.E.K).injective (he.trans (map_zero _).symm)
      exact ⟨0,by simpa [F,diagonal,eval_add,eval_mul,eval_pow] using hg⟩
    exact residual_root B hd F (line_degree a b c d e f g j hn) hf
  obtain ⟨q,hq⟩ := root
  have hq' : diagonal (a*q+e) (b*q+f) (c*q+g) (d*q+j) = 0 := by
    simpa [F,diagonal,eval_add,eval_mul,eval_pow] using hq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := zero_vector hq'
  rcases P.unit with hu | hu | hu | hu
  · simp [(hx hu).1,(hx hu).2] at h₁
  · simp [(hy hu).1,(hy hu).2] at h₂
  · simp [(hz hu).1,(hz hu).2] at h₃
  · simp [(hw hu).1,(hw hu).2] at h₄

theorem least_degree : IsLeast (Set.range size) 3 := by
  obtain ⟨P,hP,_⟩ := point_three
  refine ⟨⟨P,hP⟩,?_⟩
  rintro _ ⟨Q,rfl⟩
  have h₁ := no_degree_one Q
  have h₂ := no_degree_two Q
  have hp : 0 < size Q := Q.E.dim_pos
  omega

end Cubic
end K3TranscendentalBrauerAndZeroCycles
end
