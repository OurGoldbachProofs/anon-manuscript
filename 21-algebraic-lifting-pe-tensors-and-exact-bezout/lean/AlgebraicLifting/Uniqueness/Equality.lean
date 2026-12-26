import AlgebraicLifting.Uniqueness.Tangency
import AlgebraicLifting.Uniqueness.Radical
import AlgebraicLifting.LogConcave.PolarRigidity
import AlgebraicLifting.Convex.Zonotope

/-! Equality for the support form of a common three-dimensional simple chamber. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Matrix

variable {ρ : Type} [Fintype ρ] {D : Chamber 2 ρ}
variable {r x y : ρ → ℝ} {A : Matrix ρ ρ ℝ}

theorem null_translation (hx : x ∈ D.C) (hy : y ∈ D.C) (hr : r ∈ D.C)
    (ha : SupportMatrix D r A) (hw : ∀ z, bilinear A z (x-y) = 0) :
    ∃ v, D.K x = D.K y + {v} := by
  have e (U : Fin 2 → ρ → ℝ) (hU : ∀ j, U j ∈ D.C) :
      mixedVolume (Fin.cons (D.K x) (fun j => D.K (U j))) =
      mixedVolume (Fin.cons (D.K y) (fun j => D.K (U j))) := by
    have he (a : ρ → ℝ) :
        (Fin.cons (D.K a) (fun j => D.K (U j)) : Fin 3 → Shape 3) =
          ![D.K a,D.K (U 0),D.K (U 1)] := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨B,hb⟩ := support_matrix (hU 1)
    rw [he,he,hb.represents _ hx _ (hU 0),hb.represents _ hy _ (hU 0),
      bilinear_symm hb.symmetric x,bilinear_symm hb.symmetric y]
    have h := propagate_null hx hy hr ha hw (hU 1) hb (U 0)
    simp only [bilinear,mulVec_sub,dotProduct_sub] at h
    exact sub_eq_zero.mp h
  refine equal_volume_translation (D.body hy) (D.body hx) (D.family.pos _ hy)
    (D.family.pos _ hx) (ChamberPolar.facet_volume_eq D.family hy hx e) ?_
  have eq := e (fun _ => y) (fun _ => hy)
  rw [← term_self (D.body hy),term,term,coeff_cons,coeff_cons,eq]

theorem copy_first (P Q R : Shape 3) (p : Body P) (q : Body Q) (r' : Body R)
    {s : ℝ} (hs : 0 < s) (z : Fin 3 → ℝ) :
    mixedVolume ![{z} + s • P,Q,R] = s * mixedVolume ![P,Q,R] := by
  have e : ![{z} + s • P,Q,R] =
      fun i : Fin 3 => ({(![z,0,0] : Fin 3 → Fin 3 → ℝ) i} + ![s • P,Q,R] i) := by
    funext i
    fin_cases i
    · rfl
    · exact (zero_add Q).symm
    · exact (zero_add R).symm
  rw [e,mixedVolume_translate,← form_three,← form_three]
  exact pair_scale _ _ (fun _ => r') p q hs.le

theorem af_eq_iff_simple (hx : x ∈ D.C) (hy : y ∈ D.C) (hr : r ∈ D.C) :
    mixedVolume ![D.K x,D.K y,D.K r] ^ 2 =
      mixedVolume ![D.K x,D.K x,D.K r] * mixedVolume ![D.K y,D.K y,D.K r] ↔
    ∃ s : ℝ, 0 < s ∧ ∃ v, D.K x = s • D.K y + {v} := by
  classical
  constructor
  · obtain ⟨A,ha,_⟩ := support_matrix_graph hr
    rw [ha.represents _ hx _ hy,ha.represents _ hx _ hx,ha.represents _ hy _ hy]
    intro he
    have hp : 0 < bilinear A x y := by
      rw [← ha.represents _ hx _ hy]
      have hg (j : Fin 3) : ![x,y,r] j ∈ D.C := by
        fin_cases j <;> first | exact hx | exact hy | exact hr
      have eq : ![D.K x,D.K y,D.K r] = fun j => D.K (![x,y,r] j) := by
        funext j
        fin_cases j <;> rfl
      rw [eq]
      exact D.family.positive ⟨x,hx⟩ _ hg
    let s := bilinear A x y / bilinear A y y
    have hy' := ha.diagonal hr hy
    have hs : 0 < s := div_pos hp hy'
    have h₁ : s * bilinear A y y = bilinear A x y := div_mul_cancel₀ _ hy'.ne'
    have h₂ : bilinear A x x = s * bilinear A x y := by
      apply mul_right_cancel₀ hy'.ne'
      linear_combination -he - bilinear A x y * h₁
    refine ⟨s,hs,?_⟩
    rw [← D.scale_eq hy hs]
    apply null_translation hx (D.scale hy hs) hr ha
    refine radical ha hr hy ?_ ?_
    · rw [bilinear_right,bilinear_symm ha.symmetric y x,h₁,sub_self]
    rw [bilinear_quad ha.symmetric,h₂]
    linear_combination s * h₁
  rintro ⟨s,hs,v,hv⟩
  rw [hv,add_comm (s • D.K y),copy_first _ _ _ (D.body hy) (D.body hy) (D.body hr) hs,
    copy_first _ _ _ (D.body hy) ((show Body ({v} : Shape 3) from
      ⟨isCompact_singleton,convex_singleton _,Set.singleton_nonempty _⟩).add
      ((D.body hy).smul s)) (D.body hr) hs]
  rw [← form_three (D.K y) ({v} + s • D.K y),form,pair_symm (by decide : (0 : Fin 3) ≠ 1),
    ← form,form_three,copy_first _ _ _ (D.body hy) (D.body hy) (D.body hr) hs]
  ring

end AlgebraicLifting.Uniqueness
