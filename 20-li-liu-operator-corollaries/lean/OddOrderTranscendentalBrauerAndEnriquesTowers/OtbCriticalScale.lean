import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicSmooth
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbBinaryDivisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
noncomputable section
namespace Multi
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)

def P : ℚ[X] := ∏ j, (X^ℓ-C (Family.rad D L j : ℚ))

theorem positive : (P D L).natDegree = (ℓ+1)*ℓ := by
  have hn := (Fact.out : ℓ.Prime).ne_zero
  rw [P,natDegree_prod _ _ (fun i _ => (monic_X_pow_sub_C _ hn).ne_zero)]
  simp only [natDegree_X_pow_sub_C,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  simp [Family.Branch]

theorem nonconstant : derivative (P D L) ≠ 0 := by
  intro h
  have e := positive D L
  rw [eq_C_of_derivative_eq_zero h,natDegree_C] at e
  have := (Fact.out : ℓ.Prime).pos
  exact (show 0 < (ℓ+1)*ℓ by positivity).ne e

variable {K : Type*} [Field K] [CharZero K]

omit [Fact ℓ.Prime] in
theorem value (u : K) : aeval u (P D L) = ∏ j, (u^ℓ-(Family.rad D L j:K)) := by
  simp [P,map_prod]

theorem simple (u : K) (h : aeval u (P D L)=0) : aeval u (derivative (P D L)) ≠ 0 := by
  rw [value,Finset.prod_eq_zero_iff] at h
  obtain ⟨j,hj,eq⟩ := h
  have hne : u ≠ 0 := by
    intro t
    have hr : (Family.rad D L j : K) ≠ 0 := by exact_mod_cast Family.rad_ne D L j
    simp [t,zero_pow (Fact.out : ℓ.Prime).ne_zero,hr] at eq
  have hℓ := (Fact.out : ℓ.Prime).ne_zero
  rw [P,← Finset.mul_prod_erase _ _ hj,derivative_mul,map_add,map_mul,map_mul]
  have v : aeval u (X^ℓ-C (Family.rad D L j:ℚ))=0 := by simpa using eq
  rw [v,zero_mul,add_zero,map_prod]
  apply mul_ne_zero
  · simp [derivative_pow,hℓ,hne]
  · exact Finset.prod_ne_zero_iff.mpr fun i hi he => (Finset.mem_erase.mp hi).1
      (Family.injective_rad D L (Int.cast_injective (α := K)
        ((sub_eq_zero.mp (show u^ℓ-(Family.rad D L i:K)=0 by
          simpa using he)).symm.trans (sub_eq_zero.mp eq))))

def Branch (x : K) := x=1 ∨ x=5 ∨ x=7 ∨ x=13

def B : Finset ℕ := {1,5,7,13}

def forbidden : ℚ[X] :=
  (X*(X-3)^2+4) * ∏ a ∈ B, ((X*(a:ℚ[X])*((a:ℚ[X])+X-3)-1) *
    ∏ b ∈ B, ∏ c ∈ B, (X*((a:ℚ[X])*(b:ℚ[X])*(c:ℚ[X])+1)+(a:ℚ[X])+(b:ℚ[X])+(c:ℚ[X])-3))

theorem nonzero : forbidden ≠ 0 := by
  intro e
  have k := congrArg (aeval (4:ℚ)) e
  norm_num [forbidden,B,Finset.prod_insert] at k

def Safe (T : K) :=
  T*(T-3)^2+4 ≠ 0 ∧ ∀ a, Branch a → T*a*(a+T-3) ≠ 1 ∧
    ∀ b c, Branch b → Branch c → T*(a*b*c+1)+a+b+c-3 ≠ 0

omit [CharZero K] in
theorem fromList {a : K} (h : Branch a) : ∃ i ∈ B, (i:K)=a := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by norm_num⟩
  · exact ⟨5,by decide,by norm_num⟩
  · exact ⟨7,by decide,by norm_num⟩
  · exact ⟨13,by decide,by norm_num⟩

theorem safe {T : K} (h : aeval T forbidden ≠ 0) : Safe T := by
  rw [forbidden,map_mul,map_prod] at h
  refine ⟨by simpa [map_ofNat] using left_ne_zero_of_mul h,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := fromList ha
  have k := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) i hi
  rw [map_mul,map_prod] at k
  refine ⟨by simpa [map_ofNat,sub_eq_zero,sub_eq_iff_eq_add] using left_ne_zero_of_mul k,?_⟩
  intro b c hb hc
  obtain ⟨j,hj,rfl⟩ := fromList hb
  obtain ⟨l,hl,rfl⟩ := fromList hc
  have m := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul k) j hj
  rw [map_prod] at m
  simpa [map_ofNat] using (Finset.prod_ne_zero_iff.mp m l hl)

def Avoid (N : ℕ) := N ≠ 0 ∧ ∀ u : ℂ, aeval u (derivative (P D L))=0 →
  aeval ((N:ℂ)*aeval u (P D L)) forbidden ≠ 0

theorem available : ∃ N, Avoid D L N := by
  let S := (derivative (P D L)).rootSet ℂ ×ˢ forbidden.rootSet ℂ
  have fs : S.Finite := (rootSet_finite ..).prod (rootSet_finite ..)
  let f (z : ℂ × ℂ) := z.2 / aeval z.1 (P D L)
  have k : {n : ℕ | (n:ℂ) ∈ f '' S}.Finite :=
    (fs.image f).preimage (f := Nat.cast) Nat.cast_injective.injOn
  obtain ⟨N,hN⟩ := (k.insert 0).exists_notMem
  refine ⟨N,fun h => hN (.inl h),?_⟩
  intro u d e
  have nz : aeval u (P D L) ≠ 0 := fun v => simple D L u v d
  exact hN (.inr ⟨(u,N*aeval u (P D L)),⟨(mem_rootSet_of_ne (nonconstant D L)).mpr d,
    (mem_rootSet_of_ne nonzero).mpr e⟩,mul_div_cancel_right₀ _ nz⟩)

def scale : ℕ := Classical.choose (available D L)

theorem scale_ne : scale D L ≠ 0 := (Classical.choose_spec (available D L)).1

theorem regular (u : K) (d : aeval u (derivative (P D L))=0) :
    Safe ((scale D L:K)*aeval u (P D L)) := by
  apply safe
  intro h
  have alg : IsAlgebraic ℚ u := ⟨_,nonconstant D L,d⟩
  obtain ⟨v,e⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ u)
    (minpoly.degree_pos alg.isIntegral).ne'
  have lift (Q : ℚ[X]) (q : aeval u Q=0) : aeval v Q=0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ u q) e
  apply (Classical.choose_spec (available D L)).2 v (lift _ d)
  simpa [aeval_comp,scale] using lift (forbidden.comp (↑(scale D L)*P D L))
    (by simpa [aeval_comp] using h)

end Multi
end

end OddOrderTranscendentalBrauerAndEnriquesTowers
