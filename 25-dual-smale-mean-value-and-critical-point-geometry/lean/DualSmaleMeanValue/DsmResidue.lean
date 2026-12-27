module
public import DualSmaleMeanValue.DsmMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
namespace DualSmaleMeanValue

def shortCubic := tri (-5/6) (2/9) 1 1

def residueWeight (P : ℂ[X]) (a : ℂ) : ℂ := -1 / (a * P.derivative.derivative.eval a)

lemma short_der :
    shortCubic.derivative = C (2/3:ℂ) * ((X-C 1)*(X-C (3/2:ℂ))) := by
  unfold shortCubic tri
  simp only [map_add,derivative_X,derivative_C_mul,derivative_pow,mul_one]
  apply Polynomial.funext
  intro z
  norm_num
  ring

lemma short_roots : shortCubic.derivative.roots = 1 ::ₘ {(3/2:ℂ)} := by
  rw [short_der,roots_C_mul _ (by norm_num),roots_mul
    (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),roots_X_sub_C,roots_X_sub_C]
  rfl

lemma short_weights :
    residueWeight shortCubic 1 = 3 ∧ residueWeight shortCubic (3/2) = -2 := by
  norm_num [residueWeight,short_der,derivative_mul,derivative_C_mul]

/-- Absolute values in a single residue identity lose the sharp bound even with simple roots. -/
theorem residue_loss :
    Normal shortCubic 3 ∧ Large shortCubic 3 ∧
    shortCubic.derivative.roots = 1 ::ₘ {(3/2:ℂ)} ∧
    (shortCubic.derivative.roots.map
      (fun z => residueWeight shortCubic z * (shortCubic.eval z/z))).sum = 2/3 ∧
    (shortCubic.derivative.roots.map (fun z => ‖residueWeight shortCubic z‖)).sum = 5 ∧
    (2/3:ℝ)/5 < 1/3 := by
  have hn : Normal shortCubic 3 := tri_normal _ _ (by norm_num) (by decide : 0 < 1)
    (by decide : 0 < 1)
  have h1 : Crit shortCubic 1 := (mem_roots hn.der_ne).mp (by rw [short_roots]; simp)
  have e : shortCubic.eval 1/1 = 7/18 := by norm_num [shortCubic,tri]
  have f : shortCubic.eval (3/2)/(3/2) = 1/4 := by norm_num [shortCubic,tri]
  refine ⟨hn, ⟨1,one_ne_zero,h1,by rw [e]; norm_num⟩,short_roots,?_⟩
  rw [short_roots]
  simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.map_singleton,Multiset.sum_singleton,
    short_weights.1,short_weights.2,e,f]
  norm_num

#print axioms short_der
#print axioms short_roots
#print axioms short_weights
#print axioms residue_loss

end DualSmaleMeanValue
