import NonSplitAllGenusTwist.SeedBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! The four seed abscissas and their square classes over the dyadic field. -/
namespace NonSplitAllGenusTwist.Sample
open Polynomial Family

abbrev K := ℚ_[2]

def represents (x u : ℤ) : Prop :=
  ∃ z : K, z ≠ 0 ∧ (x : K) = u * z^2

theorem lift_unit (x : ℤ) (h : x % 8 = 1) : ∃ z : K, z^2 = x := by
  let a := (x : ℤ_[2])
  let f : Polynomial ℤ_[2] := X^2 - C a
  have hd : ‖(1 : ℤ_[2])^2 - a‖ < ‖(2:ℤ_[2])*1‖^2 := by
    obtain ⟨w,hw⟩ : (8 : ℤ) ∣ 1-x := by omega
    have e : (1 : ℤ_[2]) ^ 2 - a = (2:ℤ_[2]) ^ 3 * w := by
      have eq := congrArg (Int.cast : ℤ → ℤ_[2]) hw
      simpa [a,show (2:ℤ_[2]) ^ 3 = 8 by norm_num] using eq
    have he : ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using (PadicInt.norm_p (p := 2))
    rw [e,norm_mul,norm_pow,mul_one,he]
    linarith [PadicInt.norm_le_one (w:ℤ_[2])]
  have he : ‖aeval (1:ℤ_[2]) f‖ < ‖aeval (1:ℤ_[2]) f.derivative‖^2 := by
    simpa [f,derivative_pow] using hd
  obtain ⟨z,hz,_⟩ := hensels_lemma he
  have e : z^2 = a := by simpa [f,sub_eq_zero] using hz
  exact ⟨z, by rw [← PadicInt.coe_pow,e,PadicInt.coe_intCast]⟩

theorem rep {x u : ℤ} (d : ℕ) (v : ℤ) (he : x = 4^d*v) (h : v*u % 8 = 1) :
    represents x u := by
  obtain ⟨z,hz⟩ := lift_unit _ h
  have h0 : v*u ≠ 0 := fun e => by simp [e] at h
  have hu : (u : K) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h0
  have hn : z ≠ 0 := by
    intro e
    have : ((v*u:ℤ) : K) ≠ 0 := by exact_mod_cast h0
    apply this
    rw [← hz,e]
    norm_num
  refine ⟨(2:K)^d*z/u,div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn) hu,?_⟩
  rw [he]
  push_cast at hz ⊢
  rw [div_pow,mul_pow,hz,← pow_mul,mul_comm d 2,pow_mul]
  norm_num
  field_simp

theorem scale {x u : ℤ} (h : represents x u) (d : ℕ) :
    represents (2^(8*d)*x) u := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨(2:K)^(4*d)*z,mul_ne_zero (pow_ne_zero _ (by norm_num)) hz,?_⟩
  push_cast
  rw [he,mul_pow,← pow_mul,show 4*d*2 = 8*d by omega]
  ring

theorem paired {x y u v : ℤ} (h : represents x u) (k : represents y v) :
    represents (x*y) (u*v) := by
  obtain ⟨r,hr,rx⟩ := h
  obtain ⟨s,hs,sy⟩ := k
  refine ⟨r*s,mul_ne_zero hr hs,?_⟩
  push_cast
  rw [rx,sy]
  ring

theorem many {ι : Type} (s : Finset ι) (x u : ι → ℤ)
    (h : ∀ i ∈ s, represents (x i) (u i)) :
    represents (∏ i ∈ s, x i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact paired (h i (by simp)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def test : Fin 4 → ℤ := ![68,-3,-15,-16]
def u : Fin 4 → ℤ := ![-5,-1,-5,5]
def v : Fin 4 → ℤ := ![1,5,5,5]
def w : Fin 4 → ℤ := ![-5,-5,-1,1]

theorem three (j : Fin 4) : u j * (v j * w j) = 25 := by revert j; decide

def encode (s t : F) : ℤ := (if s = 0 then 1 else -1) * (if t = 0 then 1 else 5)

theorem codes (j : Fin 4) :
    encode (probes j 0) (probes j 2) = u j ∧
    encode (probes j 1) (probes j 3) = v j ∧ probes j 4 = 0 ∧ probes j 5 = 0 := by
  revert j
  decide +kernel

theorem inner (j : Fin 4) (z : ℤ) : represents (3*(test j+256*z)) (u j) := by
  fin_cases j <;> norm_num [u,test]
  · exact rep 1 (51+192*z) (by ring) (by omega)
  · exact rep 0 (-9+768*z) (by ring) (by omega)
  · exact rep 0 (-45+768*z) (by ring) (by omega)
  exact rep 2 (-3+48*z) (by ring) (by omega)

theorem first (j : Fin 4) (z : ℤ) : represents (3*(test j-1+512*z)) (v j) := by
  fin_cases j <;> norm_num [v,test]
  · exact rep 0 (201+1536*z) (by ring) (by omega)
  · exact rep 1 (-3+384*z) (by ring) (by omega)
  · exact rep 2 (-3+96*z) (by ring) (by omega)
  exact rep 0 (-51+1536*z) (by ring) (by omega)

theorem second (j : Fin 4) (z : ℤ) : represents (3*(test j-4+512*z)) (w j) := by
  fin_cases j <;> norm_num [w,test]
  · exact rep 3 (3+24*z) (by ring) (by omega)
  · exact rep 0 (-21+1536*z) (by ring) (by omega)
  · exact rep 0 (-57+1536*z) (by ring) (by omega)
  exact rep 1 (-15+384*z) (by ring) (by omega)

theorem outer (z : ℤ) :
    represents (3*(-1+256*z)) 5 ∧ represents (3*(-4+256*z)) 5 :=
  ⟨rep 0 (-3+768*z) (by ring) (by omega),rep 1 (-3+192*z) (by ring) (by omega)⟩

end NonSplitAllGenusTwist.Sample
