import CondensedCrown.LowerTail

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

/-- Four terms suffice below the same cap for every coordinatewise increase. -/
theorem reduction {w : Vec} (hw : ∀ i, wt i ≤ w i)
    {s b : ℝ} (h : Rep (reweight w) s b) (hs : s ≤ capRoot) :
    ∃ x y : I → Vec, frame x y ∧ Antitone (fun i => sizeAt w (x i) (y i)) ∧
        (∑ i, root (sizeAt w (x i) (y i))) ≤ s := by
  obtain ⟨a,u,p,_,_,hp,h⟩ := extract h
  obtain ⟨a',v,q,_,h₁,hq,h⟩ := extract h
  obtain ⟨c,z,r,_,h₂,hr,h⟩ := extract h
  obtain ⟨d,t,l,hl,h₃,hb,h⟩ := extract h
  let A := vecMulVec a u
  let B := vecMulVec a' v
  let C' := vecMulVec c z
  let D := vecMulVec d t
  let F := reweight w
  let E := F-A-B-C'-D
  let k := s-p-q-r-l
  change Rep E k l at h
  obtain ⟨hk,he,he'⟩ := rep_estimate h
  have htotal : 63/2 ≤ mass F := by
    have := down_contract hw F
    rw [show down w F = Z from down_base hw] at this
    exact totalZ.trans this
  have hbase : 23/10 ≤ mass (F-A-B-C') := rank_gap hw ..
  have hone : 10 ≤ mass (F-A) := distance hw a u
  have htail : k < 88/100 := by
    have h₄ : mass (F-A-B-C') ≤ l^3 + mass E := by
      exact (residual_mass _ D).trans (le_trans (add_comm _ _).le (add_le_add hb le_rfl))
    have h₅ : mass (F-A-B) ≤ r^3 + (l^3 + mass E) :=
      (residual_mass _ C').trans (le_trans (add_comm _ _).le (add_le_add hr h₄))
    have h₆ := (residual_mass (F-A) B).trans (add_le_add h₅ hq)
    have h₇ := (residual_mass F A).trans (add_le_add h₆ hp)
    exact shortTail hl h₁ h₂ h₃ (by unfold k; linarith only [hs]) he (hbase.trans h₄)
      (by linarith only [hone,h₆]) (by linarith only [htotal,h₇])
  have hm : mass E < 23/10 := by linarith only [he',pow_le_pow_left₀ hk htail.le 3]
  obtain ⟨L,hL,hv⟩ := resolvent hw E hm
  let x : I → Vec := ![a,a',c,d]
  let y : I → Vec := ![u,v,z,t]
  have hf : (∑ i, vecMulVec (x i) (y i)) = reweight w - E := by
    rw [Fin.sum_univ_four]
    change A+B+C'+D = F-E
    unfold E
    abel
  have hg : (∑ i, vecMulVec (L *ᵥ x i) (y i)) = reweight w := by
    simp_rw [← Matrix.mul_vecMulVec,← Matrix.mul_sum,hf,hL]
  obtain ⟨hxy,eq⟩ := rescale hw hg
  let m (i : I) := sizeAt w (unweight w (L *ᵥ x i)) (unweight w (y i))
  let e := Tuple.sort (fun i => -m i)
  refine ⟨(unweight w ∘ fun i => L *ᵥ x i) ∘ e,(unweight w ∘ y) ∘ e,
    fun i j => (Equiv.sum_comp e (fun f => unweight w (L *ᵥ x f) i * unweight w (y f) j)).trans
      (hxy i j),fun i j hij => neg_le_neg_iff.mp
        (Tuple.monotone_sort (fun f => -m f) hij),?_⟩
  apply (Equiv.sum_comp e (fun i => root (m i))).trans_le
  have hpos : 0 < retention E := by unfold retention; linarith only [hm]
  apply le_of_mul_le_mul_left _ (root_pos hpos)
  apply le_trans _ (restore hk htail he' hs)
  rw [Finset.mul_sum]
  have hterm (i : I) : root (retention E) * root (m i) ≤ root (mass (vecMulVec (x i) (y i))) := by
    rw [show m i = _ from eq i,← root_mul hpos.le (mass_nn _)]
    apply root_mono (mul_nonneg hpos.le (mass_nn _))
    rw [mass_rank,mass_rank,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hv _) (length_nn _)
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add (component hp) (component hq)) (component hr))
    (component hb)).trans_eq (by unfold k; ring)

end CondensedCrown.Tuned
