import TwistCompatibility.Genus2.PadicGeneral.DivCharacter
import TwistCompatibility.Genus2.PadicGeneral.DivSplit

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

section Generator

variable {K : Type*} [Field K] {g : K[X]}

def traceShift (g : K[X]) (a : K) := -(g.coeff 1 + 2*a)

/-- In the basis 1,T with T a translated root, this is the original root. -/
def alpha (g : K[X]) (a : K) : QuadraticAlgebra K (-(eval a g)) (traceShift g a) :=
  ⟨a,1⟩

theorem quadratic_form (hg : g.Monic) (hn : g.natDegree = 2) :
    g = C (g.coeff 0) + C (g.coeff 1)*X + X^2 := by
  have h := g.as_sum_range_C_mul_X_pow
  have hc := hg.coeff_natDegree
  rw [hn] at hc
  rw [hn] at h
  simpa [Finset.sum_range_succ,hc] using h

theorem quadratic_value (hg : g.Monic) (hn : g.natDegree = 2) (a : K) :
    eval a g = g.coeff 0 + g.coeff 1*a + a^2 := by
  conv => lhs; rw [quadratic_form hg hn]
  simp

theorem alpha_root (hg : g.Monic) (hn : g.natDegree = 2) (a : K) :
    aeval (alpha g a) g = 0 := by
  have ha (z : K) :
      algebraMap K (QuadraticAlgebra K (-(eval a g)) (traceShift g a)) z =
        QuadraticAlgebra.C z := rfl
  have h := congrArg (aeval (alpha g a)) (quadratic_form hg hn)
  refine h.trans ?_
  rw [map_add,map_add,map_pow,map_mul,aeval_X,aeval_C,aeval_C,ha,ha,pow_two]
  apply QuadraticAlgebra.ext
  · change g.coeff 0 + (g.coeff 1 * a + -(eval a g)*0*1) +
        (a*a + -(eval a g)*1*1) = 0
    rw [quadratic_value hg hn]
    ring
  · change (0:K) + (g.coeff 1*1 + 0*a + traceShift g a*0*1) +
        (a*1 + 1*a + traceShift g a*1*1) = 0
    unfold traceShift
    ring

def offset (g : K[X]) (a b : K) : QuadraticAlgebra K (-(eval a g)) (traceShift g a) :=
  alpha g a - algebraMap K _ b

theorem offset_value (g : K[X]) (a b : K) : offset g a b = ⟨a-b,1⟩ := by
  apply QuadraticAlgebra.ext
  · rfl
  exact sub_zero _

theorem offset_norm (hg : g.Monic) (hn : g.natDegree = 2) (a b : K) :
    (offset g a b).norm = eval b g := by
  rw [QuadraticAlgebra.norm_def,offset_value]
  simp only [traceShift,quadratic_value hg hn]
  ring

theorem product_square (hg : g.Monic) (hn : g.natDegree = 2) {a : K}
    {s : Fin 5 → K} {k : K} {l : K[X]} (h : g ∣ l^2 - polynomial s k) :
    k • (∏ i, offset g a (s i)) = (aeval (alpha g a) l)^2 := by
  obtain ⟨b,hb⟩ := h
  have he := congrArg (aeval (alpha g a)) hb
  rw [map_sub,map_mul,alpha_root hg hn,zero_mul,sub_eq_zero,map_pow] at he
  rw [he,polynomial,map_mul,map_prod,aeval_C,Algebra.smul_def]
  simp only [map_sub,aeval_X,aeval_C,offset]

end Generator

theorem character_square (hp : p ≠ 2) (hd : d ≠ 0)
    (hu : u.Monic) (hn : u.natDegree = 2) (h : u ∣ v^2 - polynomial r d)
    (ha : ∀ a, eval a u ≠ 0) (x : ℚ_[p]) :
    symbol (bit (-1 : ZMod p)) (cl (eval x u)) (cl d) +
      ∑ i, eta (offset u x (r i)) = 0 := by
  have ht (i : Fin 5) (_ : i ∈ Finset.univ) : (offset u x (r i)).norm ≠ 0 := by
    rw [offset_norm hu hn]
    exact ha _
  have hk : (∏ i, offset u x (r i)).norm ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr ht
  have hv : (aeval (alpha u x) v).norm ≠ 0 := by
    have hz : (d • (∏ i, offset u x (r i))).norm ≠ 0 := by
      rw [QuadraticAlgebra.norm_smul,smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ hd) hk
    rw [product_square hu hn h,pow_two,map_mul] at hz
    exact left_ne_zero_of_mul hz
  rw [← eta_product hp (ha x) _ _ ht,← eta_scalar (ha x) hd hk,product_square hu hn h,
    pow_two,eta_mul hp (ha x) hv hv,CharTwo.add_self_eq_zero]

end TwistCompatibility.Genus2.PadicGeneral.Mumford
