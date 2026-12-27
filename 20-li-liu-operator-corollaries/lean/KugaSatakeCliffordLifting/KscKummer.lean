import KugaSatakeCliffordLifting.KscFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open QuadraticAlgebra
variable {K : Type*} [Field K]

def cubic (a b x : K) := x^3+a*x+b

def kummerFiber (f g z : K) : Set (K × K) :=
  {p | p.1^2=f ∧ p.2^2=g ∧ p.1*p.2=z}

theorem quotientEquation {f g y v : K} (h : y^2=f) (e : v^2=g) :
    (y*v)^2=f*g := by rw [mul_pow,h,e]

theorem simultaneousSign {f g z y v : K} (h : (y,v) ∈ kummerFiber f g z) (hy : y ≠ 0) :
    kummerFiber f g z = {(y,v),(-y,-v)} := by
  change y^2 = f ∧ v^2 = g ∧ y*v = z at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  ext ⟨u,w⟩
  constructor
  · rintro ⟨h,_,e⟩
    change u^2 = y^2 at h
    change u*w=y*v at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl
    · rw [mul_left_cancel₀ hy e]
      exact Set.mem_insert _ _
    · have he : w = -v := mul_left_cancel₀ (neg_ne_zero.mpr hy) (by rw [neg_mul_neg]; exact e)
      rw [he]
      exact Set.mem_insert_of_mem _ rfl
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [kummerFiber]

theorem kummerDegree [IsAlgClosed K] [CharZero K] (a b c d x u z : K)
    (hf : cubic a b x ≠ 0) (hz : z^2=cubic a b x * cubic c d u) :
    (kummerFiber (cubic a b x) (cubic c d u) z).ncard = 2 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (cubic a b x) (by decide : 0 < 2)
  have ne : y ≠ 0 := by intro e; simp [e] at hy; exact hf hy.symm
  have mem : (y,z/y) ∈ kummerFiber (cubic a b x) (cubic c d u) z :=
    ⟨hy,by change (z/y)^2 = _; rw [div_pow,hz,hy,mul_div_cancel_left₀ _ hf],mul_div_cancel₀ z ne⟩
  rw [simultaneousSign mem ne]
  exact Set.ncard_pair fun e => ne (neg_eq_self.mp (congrArg Prod.fst e.symm))

theorem quotientRank (f : K) : Module.finrank K (Quad f) = 2 := finrank_eq_two _ _

theorem quotientRingChart {f g z : K} (hf : f ≠ 0) (hz : z^2=f*g) :
    let y := (omega : Quad f)
    let v := (z/f) • y
    y*y = f • 1 ∧ v*v = g • 1 ∧ y*v = z • 1 := by
  have h : (omega : Quad f) * omega = f • (1 : Quad f) := by
    rw [omega_mul_omega_eq_add,zero_smul,add_zero]
  dsimp
  refine ⟨h,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm,h,smul_smul,smul_smul,mul_assoc,
      show z/f*(z/f*f) = g by rw [div_mul_cancel₀ _ hf,div_mul_eq_mul_div,← sq,hz,mul_div_cancel_left₀ _ hf]]
  · rw [mul_smul_comm,h,smul_smul,div_mul_cancel₀ _ hf]

end KugaSatakeCliffordLifting
