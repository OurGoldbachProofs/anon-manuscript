import GraphMatroidUltimateCore.ShearData

/-!
Integrate the quadratic vertical difference on each of the three axes
over the prime field, keeping the horizontal affine dependence explicit.
-/

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

structure ShearChart (p : ℕ) [Fact p.Prime] where
  d : ZMod p
  γ : ZMod p
  δ : ZMod p
  m : ZMod p
  w : ZMod p
  r : ZMod p
  s : ZMod p
  W : ZMod p
  hd : d ≠ 0
  hc : δ ≠ 0
  hm : d*r = m*δ

def shearPolynomial (a b c t : K) :=
  a * (t*(t-1)*(2*t-1)/(2*3)) + b * (t*(t-1)/2) + c*t

theorem shearPolynomial_step (hp : 5 ≤ p) (a b c t : K) :
    shearPolynomial a b c (t+1) - shearPolynomial a b c t = a*t^2 + b*t + c := by
  have h2 := twoUnit (p:=p) (by omega)
  have h3 : (3 : K) ≠ 0 := by
    change ((3 : ℕ) : K) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  unfold shearPolynomial
  field_simp
  ring

def shearPrimitive (δ a b c y : K) := shearPolynomial (a*δ^2) (b*δ) c (y/δ)

theorem shearPrimitive_step (hp : 5 ≤ p) (δ a b c y : K) (hc : δ ≠ 0) :
    shearPrimitive δ a b c (y+δ) - shearPrimitive δ a b c y = a*y^2 + b*y + c := by
  rw [shearPrimitive, shearPrimitive, add_div, div_self hc, shearPolynomial_step hp]
  field_simp

def shearTail (z : ShearChart p) (y : K) :=
  shearPrimitive z.δ (1/2-z.m/z.d) (z.s-(z.m*(z.γ+z.δ)+z.w)/z.d)
    (z.W-z.γ*(z.m*z.δ+z.w)/z.d) y

def shearPhase (z : ShearChart p) (x : V K) :=
  ((z.m*x.2+z.w)/z.d)*x.1 + shearTail z x.2

theorem shearPhase_zero (z : ShearChart p) : shearPhase z 0 = 0 := by
  simp [shearPhase,shearTail,shearPrimitive,shearPolynomial]

theorem shearPhase_T (z : ShearChart p) (x : V K) :
    shearPhase z (loc 0 (z.d,0) x) - shearPhase z x = z.m*x.2 + z.w := by
  have hd := z.hd
  simp [shearPhase,loc,skew]
  field_simp
  ring

theorem shearPhase_L (hp : 5 ≤ p) (z : ShearChart p) (x : V K) :
    shearPhase z (loc 1 (z.γ,z.δ) x) - shearPhase z x =
      x.2^2/2 + z.r*x.1 + z.s*x.2 + z.W := by
  have hd := z.hd
  have h2 := twoUnit (p:=p) (by omega)
  simp only [shearPhase,loc,skew,Prod.fst_add,Prod.snd_add,one_mul]
  have e : shearTail z (x.2+z.δ) - shearTail z x.2 =
      (1/2-z.m/z.d)*x.2^2 + (z.s-(z.m*(z.γ+z.δ)+z.w)/z.d)*x.2 +
      (z.W-z.γ*(z.m*z.δ+z.w)/z.d) := shearPrimitive_step hp _ _ _ _ _ z.hc
  rw [sub_eq_iff_eq_add.mp e,show z.r = z.m*z.δ/z.d from
    (eq_div_iff hd).mpr (by rw [mul_comm,z.hm])]
  field_simp
  ring

def shearActT (z : ShearChart p) := cubeStep 0 0 0 z.m z.w (z.d,0)
def shearActL (z : ShearChart p) := cubeStep 0 1 z.r z.s z.W (z.γ,z.δ)

def shearR (a : ShearData p) : ShearChart p :=
  ⟨1,0,a.β,a.m+1,a.u,a.r,a.s,a.U,one_ne_zero,a.hb,by rw [one_mul,add_comm,a.hr]⟩

def shearC (a : ShearData p) : ShearChart p :=
  ⟨a.d,a.γ,a.δ,a.m,a.w,a.r+a.δ,a.s+a.δ,a.W,a.hd,a.hc,a.hm⟩

def shearS (a : ShearData p) : ShearChart p :=
  ⟨1+a.d,a.γ,a.β+a.δ,a.m+1,a.u+a.w,a.r+a.δ,a.s+a.δ,a.U+a.W,a.he,a.hz,
    by linear_combination a.hm + a.hr⟩

theorem shearRowT (a : ShearData p) : cubeRow 0 (shearFirst a) = shearActT (shearR a) := rfl

theorem shearRowL (a : ShearData p) : cubeRow 0 (shearSecond a) = shearActL (shearR a) := by
  simp [cubeRow,shearSecond,shearL,shearActL,shearR]

theorem shearColT (a : ShearData p) : cubeCol 0 (shearFirst a) = shearActT (shearC a) := by
  simp [cubeCol,shearFirst,shearT,shearActT,shearC]

theorem shearColL (a : ShearData p) : cubeCol 0 (shearSecond a) = shearActL (shearC a) := by
  simp [cubeCol,shearSecond,shearL,shearActL,shearC]

theorem shearProductT (hp : 5 ≤ p) (a : ShearData p) (x y : Point K) :
    op (factor 0 0) (shearActT (shearR a) x) (shearActT (shearC a) y) =
      shearActT (shearS a) (op (factor 0 0) x y) := by
  simpa [shearActT,shearR,shearC,shearS] using
    cubeProduct hp 0 0 0 a.m a.u a.w (1,0) (a.d,0) x y

theorem shearProductL (hp : 5 ≤ p) (a : ShearData p) (x y : Point K) :
    op (factor 0 0) (shearActL (shearR a) x) (shearActL (shearC a) y) =
      shearActL (shearS a) (op (factor 0 0) x y) := by
  simpa [shearActL,shearR,shearC,shearS] using
    cubeProduct hp 0 1 a.r a.s a.U a.W (0,a.β) (a.γ,a.δ) x y

end
end GraphMatroidUltimate
