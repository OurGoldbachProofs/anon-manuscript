import TwistCompatibility.Genus2.NonSplit.Kummer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open Polynomial
variable {K I : Type} [Field K] [Fintype I] {f : I → K[X]}

theorem norm_linear {g : K[X]} (hg : g.Monic) (x : K) :
    Algebra.norm K (AdjoinRoot.of g x - AdjoinRoot.root g) = eval x g := by
  let b := AdjoinRoot.powerBasis hg.ne_zero
  have hp : minpoly K b.gen = g := by
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hg.ne_zero,hg.leadingCoeff,inv_one,C_1,mul_one]
  change Algebra.norm K (algebraMap K (AdjoinRoot g) x - b.gen) = _
  rw [Algebra.norm_eq_matrix_det b.basis,map_sub,AlgHom.commutes]
  exact ((Matrix.eval_charpoly (Algebra.leftMulMatrix b.basis b.gen) x).symm.trans
    (congrArg (eval x) ((charpoly_leftMulMatrix b).trans hp)))

def factorNorm (u : AlgebraUnits f) (h : Pairwise (fun i j => IsCoprime (f i) (f j))) : K :=
  ∏ i, Algebra.norm K (units f h u i).val

theorem factorNorm_mul (u v : AlgebraUnits f) (h : Pairwise (fun i j => IsCoprime (f i) (f j))) :
    factorNorm (u*v) h = factorNorm u h * factorNorm v h := by
  simp [factorNorm,Finset.prod_mul_distrib]

theorem factorNorm_abscissa (h : Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hm : ∀ i, (f i).Monic) {x c : K} (hx : eval x (∏ i, f i) ≠ 0) (hc : c ≠ 0) :
    factorNorm (abscissa f x c hx hc) h =
      c ^ (∏ i, f i).natDegree * eval x (∏ i, f i) := by
  rw [factorNorm,natDegree_prod_of_monic _ f (fun i _ => hm i),eval_prod,
    ← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [abscissa_eval,map_mul,norm_linear (hm i),← AdjoinRoot.algebraMap_eq,Algebra.norm_algebraMap,
    (AdjoinRoot.powerBasis (hm i).ne_zero).finrank,AdjoinRoot.powerBasis_dim]

theorem norm_quintic (h : Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hm : ∀ i, (f i).Monic) (hn : (∏ i, f i).natDegree = 5) {x y d : K}
    (hx : eval x (∏ i, f i) ≠ 0) (hd : d ≠ 0) (hy : y^2 = d * eval x (∏ i, f i)) :
    IsSquare (factorNorm (abscissa f x d hx hd) h) := by
  rw [factorNorm_abscissa h hm,hn,isSquare_iff_exists_sq]
  exact ⟨d^2*y,by rw [mul_pow,hy]; ring⟩

/-- In the even chart two abscissas give a difference class. Using the
product in place of a quotient changes the representative by a square. -/
theorem norm_sextic (h : Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hm : ∀ i, (f i).Monic) {x y x' y' d : K} (hd : d ≠ 0)
    (hx : eval x (∏ i, f i) ≠ 0) (hx' : eval x' (∏ i, f i) ≠ 0)
    (hy : y^2 = d * eval x (∏ i, f i)) (hy' : y'^2 = d * eval x' (∏ i, f i)) :
    IsSquare (factorNorm (abscissa f x 1 hx one_ne_zero * abscissa f x' 1 hx' one_ne_zero) h) := by
  rw [factorNorm_mul,factorNorm_abscissa h hm,factorNorm_abscissa h hm,one_pow,one_mul,one_mul,
    isSquare_iff_exists_sq]
  exact ⟨y*y'/d,by rw [div_pow,mul_pow,hy,hy']; field_simp⟩

end TwistCompatibility.Genus2.NonSplit
