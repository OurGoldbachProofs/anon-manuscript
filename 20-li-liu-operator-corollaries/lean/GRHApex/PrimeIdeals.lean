module

public import GRHApex.IntegralBasis
public import GRHApex.IdealRecurrence
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
namespace IQ
open NumberField Ideal

variable (K : Type*) [Field K] [NumberField K]

/-- An ideal of prime norm is the kernel of a unique map to the prime field. -/
theorem prime_norm_card {p : ℕ} (hp : p.Prime) :
    (ideals K p).ncard = Nat.card (𝓞 K →+* ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (𝓞 K →+* ZMod p) → ideals K p := fun g => ⟨RingHom.ker g, by
    change absNorm (RingHom.ker g) = p
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective g)).toEquiv,
      Nat.card_eq_fintype_card,ZMod.card]⟩
  have hi : Function.Injective f := by
    intro g g' he
    have hk : RingHom.ker g = RingHom.ker g' := congrArg Subtype.val he
    ext x
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective (g x)
    have hv : x - z ∈ RingHom.ker g := by simp [RingHom.mem_ker,hz]
    rw [hk,RingHom.mem_ker,map_sub,map_intCast,sub_eq_zero,hz] at hv
    exact hv.symm
  have hs : Function.Surjective f := by
    rintro ⟨P,hP⟩
    change absNorm P = p at hP
    rw [Ideal.absNorm_eq_natCard] at hP
    have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (hP.symm ▸ hp.ne_zero)
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
    rw [Nat.card_eq_fintype_card] at hP
    let e := (ZMod.ringEquivOfPrime _ hp hP).symm
    refine ⟨e.toRingHom.comp (Ideal.Quotient.mk P), Subtype.ext ?_⟩
    change RingHom.ker (e.toRingHom.comp (Ideal.Quotient.mk P)) = P
    rw [RingHom.ker_comp_of_injective _ e.injective,Ideal.mk_ker]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm

variable (B : Module.Basis (Fin 2) ℤ (𝓞 K))

def affine (u v : ℤ) : 𝓞 K := u • B 0 + v • B 1

omit [NumberField K] in
theorem affine_decomp (y : 𝓞 K) :
    affine K B (B.repr y 0) (B.repr y 1) = y := by
  simpa only [Fin.sum_univ_two,affine] using B.sum_repr y

omit [NumberField K] in
theorem affine_mul (h : B 0 = 1) (u v w z : ℤ) :
    affine K B u v * affine K B w z =
      affine K B (u*w + v*z*constantTerm K B)
        (u*z + v*w + v*z*linearTerm K B) := by
  simp only [affine,zsmul_eq_mul,h,mul_one,Int.cast_add,Int.cast_mul]
  linear_combination (v:𝓞 K) * (z:𝓞 K) * relation K B h

variable {p : ℕ}

def evaluate (x : ZMod p) (y : 𝓞 K) : ZMod p :=
  B.repr y 0 + (B.repr y 1:ZMod p) * x

omit [NumberField K] in
theorem evaluate_affine (x : ZMod p) (u v : ℤ) :
    evaluate K B x (affine K B u v) = u + (v:ZMod p) * x := by
  simp only [evaluate,affine,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
  simp

def liftRoot (h : B 0 = 1) (x : ZMod p)
    (hx : x*x = constantTerm K B + (linearTerm K B : ZMod p)*x) :
    𝓞 K →+* ZMod p where
  toFun := evaluate K B x
  map_zero' := by simp [evaluate]
  map_one' := by
    change evaluate K B x 1 = 1
    rw [← h]
    simp [evaluate]
  map_add' := by
    intro y z
    simp [evaluate, add_mul, add_add_add_comm]
  map_mul' := by
    intro y z
    change evaluate K B x (y*z) = evaluate K B x y * evaluate K B x z
    rw [← affine_decomp K B y,← affine_decomp K B z,affine_mul K B h,
      evaluate_affine,evaluate_affine,evaluate_affine]
    push_cast
    linear_combination -(B.repr y 1:ZMod p) * (B.repr z 1:ZMod p) * hx

omit [NumberField K] in
theorem hom_card (h : B 0 = 1) (p : ℕ) :
    Nat.card (𝓞 K →+* ZMod p) =
      Nat.card {x : ZMod p // x*x = constantTerm K B + (linearTerm K B:ZMod p)*x} := by
  let f : (𝓞 K →+* ZMod p) →
      {x : ZMod p // x*x = constantTerm K B + (linearTerm K B:ZMod p)*x} :=
    fun g => ⟨g (B 1),by
      rw [← map_mul,relation K B h,map_add,map_mul,map_intCast,map_intCast]⟩
  have hi : Function.Injective f := by
    intro g g' he
    have hx : g (B 1) = g' (B 1) := congrArg Subtype.val he
    ext y
    rw [← presentation K B h y]
    simp only [map_add,map_mul,map_intCast,hx]
  have hs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    refine ⟨liftRoot K B h x hx,Subtype.ext ?_⟩
    change evaluate K B x (B 1) = x
    simp [evaluate]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

end IQ
end
end GRHApex
