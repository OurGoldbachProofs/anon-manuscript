import CondensedZenith.LowerProjection
import CondensedZenith.LowerEdge

/-! The five initial rays and the first total-mass halfspace. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

def simplex : Finset Plane :=
  {⟨![-1,0,0,0],-1⟩,⟨![1,-1,0,0],0⟩,⟨![0,1,-1,0],0⟩,⟨![0,0,1,-(23/10)],0⟩,horizon}
def totalPlane : Plane := projectPlane ⟨![1,1,1,1],mass Z⟩
def initialRays : Finset Vec :=
  {![0,0,0,0],![1,0,0,0],![1,1,0,0],![1,1,1,0],![1,1,1,10/23]}

lemma simplexBounded : noEscape simplex := by
  intro d hd
  by_contra! bad
  apply hd
  simp [simplex,horizon,pairing,Fin.sum_univ_four] at bad
  obtain ⟨a,b,c,f,g⟩ := bad
  funext i
  fin_cases i <;> norm_num <;> linarith only [a,b,c,f,g]

lemma isolatedRows (P : Finset Plane) (z : Vec) :
    isolated P z ↔ ∀ d : Vec,
      (∀ f ∈ P, f.rhs = pairing f.coeff z → pairing f.coeff d = 0) → d = 0 := by
  simp [isolated,tight]

lemma rayVertex {z : Vec} (hz : z ∈ initialRays) : vertex simplex z := by
  simp only [initialRays,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [vertex,feasible,isolatedRows,simplex,horizon,pairing,Fin.sum_univ_four] <;>
    intro d <;> intros <;> funext i <;> fin_cases i <;> norm_num <;> linarith

lemma vertexRay {z : Vec} (hz : vertex simplex z) : z ∈ initialRays := by
  have rule (a : Vec)
      (ht : ∀ f ∈ simplex, f.rhs = pairing f.coeff z → f.rhs = pairing f.coeff a) :
      z = a := by
    refine (sub_eq_zero.mp (hz.2 (a-z) (fromFace ?_))).symm
    intro f hf
    obtain ⟨hp,he⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hp,ht _ hp he⟩
  simp [simplex,horizon,pairing,Fin.sum_univ_four] at rule
  simp only [initialRays,mem_insert,mem_singleton]
  by_cases h₀ : 1 = z 0
  · right
    by_cases h₁ : 0 = z 0 + -z 1
    · right
      by_cases h₂ : 0 = z 1 + -z 2
      · right
        by_cases h₃ : 0 = z 2 + -(23/10 * z 3)
        · right
          apply rule <;> norm_num
          intro he
          linarith only [h₀,h₁,h₂,h₃,he]
        · left
          apply rule <;> norm_num
          exact h₃
      · left
        apply rule <;> norm_num
        exact h₂
    · left
      apply rule <;> norm_num
      exact h₁
  · left
    apply rule <;> norm_num
    exact h₀

theorem raysExact (z : Vec) : z ∈ initialRays ↔ vertex simplex z :=
  ⟨rayVertex,vertexRay⟩

lemma startSlice : slice startPlanes = insert totalPlane simplex := by
  simp only [slice,startPlanes,image_insert,image_singleton,totalPlane,simplex]
  ext f
  simp [projectPlane,horizon]
  tauto

end CondensedZenith.Anisotropic
