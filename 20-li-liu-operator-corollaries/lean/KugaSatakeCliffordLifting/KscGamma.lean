import KugaSatakeCliffordLifting.KscCayley
import KugaSatakeCliffordLifting.KscSpin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Quaternion CliffordAlgebra
variable {K : Type*} [Field K]

def octB (d : K) : LinearMap.BilinForm K (Oct K) :=
  LinearMap.mk₂ K (fun x y => (x.1 * star y.1).re - d * (x.2 * star y.2).re)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, add_mul, re_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd,smul_mul_assoc,re_smul,smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, star_add, mul_add, re_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, Quaternion.star_smul, mul_smul_comm,
      re_smul,smul_eq_mul]; ring)

def octForm (d : K) := (octB d).toQuadraticMap

theorem octEval (d : K) (x : Oct K) : octForm d x = octNorm d x := rfl

theorem octSymm (d : K) (x y : Oct K) : octB d x y = octB d y x := by
  have r (a b : ℍ[K]) : (a * star b).re = (b * star a).re := by
    rw [← re_star (a * star b), star_mul, star_star]
  simp only [octB, LinearMap.mk₂_apply]
  rw [r x.1, r x.2]

theorem starOct (x : Oct K) : octStar (octStar x) = x := by simp [octStar]

theorem cayleyRight (d : K) (x y : Oct K) :
    cayley d (cayley d y x) (octStar x) = octNorm d x • y := by
  have e := congrArg octStar (cayleyLeft d (octStar x) (octStar y))
  rw [starOct, cayleyConjugate, cayleyConjugate, starOct, starOct] at e
  rw [e]
  simp [octStar,octNorm,normSq_neg]
  rfl

def para (d : K) (x y : Oct K) := octStar (cayley d x y)

theorem paraFirst (d : K) (x y : Oct K) : para d (para d x y) x = octNorm d x • y := by
  rw [para, para, cayleyConjugate, starOct, cayleyLeft]

theorem paraSecond (d : K) (x y : Oct K) : para d x (para d y x) = octNorm d x • y := by
  rw [para, para, cayleyConjugate, starOct, cayleyRight]

theorem tensorB (d : K) (x y z : Oct K) : octB d (para d x y) z = trilinear d x y z := by
  let a := cayley d x y
  change (star a.1 * star z.1).re - d * ((-a.2) * star z.2).re =
    (a.1*z.1 + d • (star z.2 * a.2)).re
  rw [← star_mul, re_star, realSwap z.1, neg_mul,re_neg,realSwap a.2,re_add,re_smul,smul_eq_mul]
  ring

abbrev DoubleOct (K : Type*) [Field K] := Oct K × Oct K

def gamma (d : K) : Oct K →ₗ[K] Module.End K (DoubleOct K) :=
  LinearMap.mk₂ K (fun x s => (para d s.2 x, para d x s.1))
    (by intros; simp [para,octStar,cayley,add_mul,mul_add,smul_add,add_add_add_comm]; exact ⟨add_comm _ _,add_comm _ _⟩)
    (by intros; simp [para,octStar,cayley,smul_comm d,smul_add])
    (by intros; simp [para,octStar,cayley,add_mul,mul_add,smul_add,add_add_add_comm]; exact ⟨add_comm _ _,add_comm _ _⟩)
    (by intros; simp [para,octStar,cayley,smul_comm d,smul_add])

theorem gammaValue (d : K) (x : Oct K) (s : DoubleOct K) :
    gamma d x s = (para d s.2 x, para d x s.1) := rfl

theorem gammaSquare (d : K) (x : Oct K) :
    gamma d x * gamma d x = algebraMap K _ (octForm d x) := by
  apply LinearMap.ext
  intro s
  rw [mul_apply_eq_comp, gammaValue, gammaValue, paraFirst, paraSecond, octEval,
    Algebra.algebraMap_eq_smul_one]
  rfl

def cliffAction (d : K) : CliffordAlgebra (octForm d) →ₐ[K] Module.End K (DoubleOct K) :=
  CliffordAlgebra.lift _ ⟨gamma d,gammaSquare d⟩

theorem gammaVector (d : K) (v : Oct K) : cliffAction d (ι (octForm d) v) = gamma d v :=
  lift_ι_apply _ _ _

def totalB (d : K) : LinearMap.BilinForm K (DoubleOct K) :=
  (octB d).comp (LinearMap.fst K _ _) (LinearMap.fst K _ _) +
  (octB d).comp (LinearMap.snd K _ _) (LinearMap.snd K _ _)

theorem gammaAdjoint (d : K) (x : Oct K) (s t : DoubleOct K) :
    totalB d (gamma d x s) t = totalB d s (gamma d x t) := by
  change octB d (para d s.2 x) t.1 + octB d (para d x s.1) t.2 =
    octB d s.1 (para d t.2 x) + octB d s.2 (para d x t.1)
  rw [octSymm d s.1,octSymm d s.2,tensorB,tensorB,tensorB,tensorB,cyclicReal d s.2,
    cyclicReal d t.2, add_comm]

theorem actionAdjoint (d : K) (a : CliffordAlgebra (octForm d)) (s t : DoubleOct K) :
    totalB d (cliffAction d a s) t = totalB d s (cliffAction d (reverse a) t) := by
  induction a using CliffordAlgebra.left_induction generalizing t with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [LinearMap.smul_apply,map_smul]
    rfl
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy]
  | ι_mul x v ih =>
    rw [reverse.map_mul, reverse_ι, map_mul, map_mul, gammaVector, mul_apply_eq_comp,
      mul_apply_eq_comp, gammaAdjoint, ih]

end KugaSatakeCliffordLifting
