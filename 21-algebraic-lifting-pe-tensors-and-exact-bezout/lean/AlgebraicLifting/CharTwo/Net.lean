import AlgebraicLifting.CharTwo.Sieve
import AlgebraicLifting.CharTwo.GraphLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Field K]
open AlgebraicLifting.CharTwo.Graph (A pair quadric graphQuadric graphDisjoint)

structure Net (ι K : Type) [Field K] where
  W : Matrix ι ι K
  e : ι → K
  C : ι → V K ≃ₗ[K] V K
  symp : ∀ i a b, pair (C i a) (C i b) = pair a b
  flag : ∀ i, e i ^ 2 = e i

namespace Net
variable (D : Net ι K)
section
variable [Fintype ι]
def row (w : ι → K) (v : ι → V K) := ∑ i, w i • v i
def sol (z : ι → K) (v : ι → V K) := ∀ i,
    D.C i (row (D.W i) v) = (A 0 (D.e i) (z i)).mulVec (D.C i (v i))
def Good (z : ι → K) := ∀ v, D.sol z v → v = 0

theorem coord (w : ι → K) (v : ι → V K) (a : Fin 2) :
    row w v a = w ⬝ᵥ (fun i => v i a) := by simp [row,dotProduct]
end
section
variable [CharP K 2]
-- The coordinate calculation is adapted from FourierProof.
def coef (i : ι) (a : Fin 2) := D.C i (Pi.single a 1) 0 + D.C i (Pi.single a 1) 1

def sqpart (i : ι) (a : Fin 2) (x z : K) :=
  D.e i * D.C i (Pi.single a 1) 0 * D.C i (Pi.single a 1) 1 * x^2 +
    (coef D i a * z + (0 * coef D i a + D.e i * D.C i (Pi.single a 1) 1)*x)^2

lemma sqadd (i : ι) (a : Fin 2) (x z y w : K) :
    sqpart D i a (x+y) (z+w) = sqpart D i a x z + sqpart D i a y w := by
  unfold sqpart
  rw [add_pow_char, mul_add (coef D i a), mul_add _ x y,
    add_add_add_comm, add_pow_char]
  ring

lemma coords {K : Type} [Field K] (D : Net ι K) (i : ι) (v : V K) (a : Fin 2) :
    D.C i v a = v 0 * D.C i (Pi.single 0 1) a + v 1 * D.C i (Pi.single 1 1) a := by
  have h : v = v 0 • (Pi.single 0 1 : V K) + v 1 • (Pi.single 1 1 : V K) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rfl

lemma quad (i : ι) (v u : V K) (x y z w l r : K)
    (h0 : v 0 = x) (h1 : v 1 = y) (hu : u 0 = z+l) (hv : u 1 = w+r) :
    quadric 0 (D.e i) (D.C i v) (D.C i u) =
      x*(w+r) + y*(z+l) + D.e i*x*y + sqpart D i 0 x z + sqpart D i 1 y w +
      (coef D i 0*l)^2 + (coef D i 1*r)^2 := by
  have h := D.symp i (Pi.single 0 1) (Pi.single 1 1)
  simp [pair] at h
  rw [quadric, D.symp]
  simp only [pair, coords D i v, coords D i u, h0,h1,hu,hv, sqpart, coef]
  simp only [add_pow_char, mul_pow]
  linear_combination D.e i*x*y*h


variable [Fintype ι]
def model : Model ι K where
  W := D.W
  e := D.e
  L := {
    toFun z i := sqpart D i 0 (z.1 i) (D.W i ⬝ᵥ z.1) + sqpart D i 1 (z.2 i) (D.W i ⬝ᵥ z.2)
    map_zero' := by ext; simp [sqpart]
    map_add' x y := by
      ext i
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,dotProduct_add,sqadd]
      ring }
  low := by
    intro i hi z hx hy
    simp [sqpart,hx,hy,hi]

def split (v : ι → V K) : Vec ι K := (fun i => v i 0, fun i => v i 1)



theorem valid {z : ι → K} {v : ι → V K} (h : D.sol z v)
    (hv : ∀ i, v i ≠ 0) (hz : ∀ i, z i ≠ 0) : D.model.allowed (split v) := by
  constructor
  · funext i
    have hq := D.quad i (v i) (row (D.W i) v) (v i 0) (v i 1)
      (D.W i ⬝ᵥ (split v).1) (D.W i ⬝ᵥ (split v).2) 0 0 rfl rfl
      (by rw [add_zero]; exact coord _ _ _) (by rw [add_zero]; exact coord _ _ _)
    rw [h i,graphQuadric _ _ _ _ (D.flag i)] at hq
    simp only [Model.Q,model,AddMonoidHom.coe_mk,ZeroHom.coe_mk,split,Pi.zero_apply]
    simp only [split,add_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow] at hq
    linear_combination -hq
  · intro i he hu
    have he' : D.e i = 0 := he
    have hh : row (D.W i) v = 0 := by
      ext a
      rw [coord]
      fin_cases a
      · exact congrFun hu 0
      · exact congrFun hu 1
    have hi := h i
    rw [hh,map_zero,he'] at hi
    have hz' := graphDisjoint (s := (0:K)) (e := 0) (hz i)
      (v := D.C i (v i)) (by rw [← hi]; simp [A]; ext k; fin_cases k <;> rfl)
    exact hv i ((D.C i).map_eq_zero_iff.mp hz')

end
end Net
end AlgebraicLifting.CharTwo.Directed
