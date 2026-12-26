import AlgebraicLifting.Resultants.Linear
import AlgebraicLifting.Resultants.Restriction
import AlgebraicLifting.Resultants.BlockCount

/-! Intersection with a line by a Sylvester determinant on its two-dimensional kernel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix Module

variable {R : Type*} [CommRing R] {d : Fin 3 → ℕ}

theorem zero_last_row (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R} (h : f 2 = 0) :
    (macaulayMatrix d f).det = 0 := by
  have hp : 0 < (block d 2).card := by rw [(block_sizes hd).2.2]; exact Nat.mul_pos (hd 0) (hd 1)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hp
  apply det_eq_zero_of_column_eq_zero t
  intro s
  rw [macaulayMatrix,submatrix_apply,pivot,fullMatrix_place,show f (tag t) = 0 by rw [mem_block.mp ht,h],zero_mul]
  rfl

theorem resultant_zero_last (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hz : f 2 = 0) :
    macaulayRes d hd f = 0 := by
  let g := fun i => if i = 2 then 0 else genericForm d i
  have hg (i : Fin 3) : (g i).IsHomogeneous (d i) := by
    unfold g
    split_ifs
    · exact isHomogeneous_zero _ _ _
    exact generic_hom d i
  have h := specialization_formula hd hg
  have he : ∀ i, i ≠ (2 : Fin 3) → g i = genericForm d i := fun i hi => by simp [g,hi]
  rw [zero_last_row hd (show g 2 = 0 by simp [g]),omit_block 2 he] at h
  have hr : macaulayRes d hd g = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (factor_ne_zero hd 2)
  have hm : (fun i => MvPolynomial.map (specialize d f) (g i)) = f := by
    funext i
    by_cases hi : i = 2
    · simp [g,hi,hz]
    rw [he i hi]
    exact congrFun (specialize_forms hf) i
  have hs := congrArg (specialize d f) hr
  rwa [map_macaulayRes,hm,map_zero] at hs

variable {K : Type} [Field K]

/-- A basis of the two-dimensional kernel, with projective points represented once
by the first vector and once each by the affine pencil t u + v. -/
structure LineFrame (l : Form K) where
  u : Fin 3 → K
  v : Fin 3 → K
  first_ne : u ≠ 0
  pencil_ne : ∀ t : K, t • u + v ≠ 0
  first_mem : eval u l = 0
  pencil_mem : ∀ t : K, eval (t • u + v) l = 0
  covers : ∀ x : Fin 3 → K, eval x l = 0 → ∃ a b : K, x = a • u + b • v

def kernelFrame {l : Form K} (hl : l.IsHomogeneous 1) (hn : l ≠ 0) : LineFrame l := by
  let L := lineFunctional l
  have hc : finrank K L.ker = 2 := by
    have h := Dual.finrank_ker_add_one_of_ne_zero (lineFunctional_ne hl hn)
    rw [finrank_pi,Fintype.card_fin] at h
    exact Nat.add_right_cancel (show finrank K L.ker + 1 = 2 + 1 from h)
  let e : (Fin 2 → K) ≃ₗ[K] L.ker := (finBasisOfFinrankEq _ _ hc).equivFun.symm
  let E := L.ker.subtype.comp e.toLinearMap
  let u₀ : Fin 2 → K := ![1,0]
  let v₀ : Fin 2 → K := ![0,1]
  have hE (w : Fin 2 → K) : eval (E w) l = 0 := by
    rw [← lineFunctional_apply hl]
    exact (e w).property
  have hnE (w : Fin 2 → K) (hw : w ≠ 0) : E w ≠ 0 := by
    intro he
    apply hw
    apply e.injective
    rw [map_zero]
    exact Subtype.ext he
  refine ⟨E u₀,E v₀,hnE _ ?_,?_,hE _,?_,?_⟩
  · exact fun h => one_ne_zero (congrFun h 0)
  · intro t
    rw [← map_smul,← map_add]
    apply hnE
    intro h
    have := congrFun h 1
    simp [u₀,v₀] at this
  · intro t
    rw [← map_smul,← map_add]
    exact hE _
  intro x hx
  rw [← lineFunctional_apply hl] at hx
  obtain ⟨w,hw⟩ := e.surjective (⟨x,hx⟩ : L.ker)
  refine ⟨w 0,w 1,?_⟩
  have he : w 0 • u₀ + w 1 • v₀ = w := by
    funext i
    fin_cases i <;> simp [u₀,v₀]
  rw [← map_smul,← map_smul,← map_add,he]
  exact (congrArg Subtype.val hw).symm

theorem scaled_zero {p : Form K} {a : ℕ} (hp : p.IsHomogeneous a) {t : K} (ht : t ≠ 0)
    {x : Fin 3 → K} (hx : eval (t • x) p = 0) : eval x p = 0 := by
  rw [hp.eval_smul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ ht)

theorem frame_iff [IsAlgClosed K] {f : Fin 3 → Form K}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i)) (L : LineFrame (f 2)) :
    macaulayRes d hd f = 0 ↔ sylvesterRes (d 0) (d 1)
        (pencil L.u L.v (f 0)) (pencil L.u L.v (f 1)) = 0 := by
  rw [macaulay_iff hd hf,binary_pencil_iff (Nat.add_pos_left (hd 0) _) (hf 0) (hf 1)]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,b,rfl⟩ := L.covers x (h 2)
    by_cases hb : b = 0
    · subst b
      simp only [zero_smul,add_zero] at hx h
      have ha : a ≠ 0 := fun e => hx (by rw [e,zero_smul])
      exact .inl ⟨scaled_zero (hf 0) ha (h 0),scaled_zero (hf 1) ha (h 1)⟩
    have he : a • L.u + b • L.v = b • ((a/b) • L.u + L.v) := by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ hb]
    rw [he] at h
    exact .inr ⟨a/b,scaled_zero (hf 0) hb (h 0),scaled_zero (hf 1) hb (h 1)⟩
  rintro (⟨h₀,h₁⟩ | ⟨t,h₀,h₁⟩)
  · exact ⟨L.u,L.first_ne,fun i => by fin_cases i; exact h₀; exact h₁; exact L.first_mem⟩
  exact ⟨_,L.pencil_ne t,fun i => by fin_cases i; exact h₀; exact h₁; exact L.pencil_mem t⟩

theorem line_section_iff [IsAlgClosed K] {f : Fin 3 → Form K}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i)) (hl : d 2 = 1) :
    macaulayRes d hd f = 0 ↔ f 2 = 0 ∨ ∃ L : LineFrame (f 2),
      sylvesterRes (d 0) (d 1) (pencil L.u L.v (f 0)) (pencil L.u L.v (f 1)) = 0 := by
  constructor
  · intro hr
    by_cases h : f 2 = 0
    · exact .inl h
    let L := kernelFrame (hl ▸ hf 2) h
    exact .inr ⟨L,(frame_iff hd hf L).mp hr⟩
  rintro (hz | ⟨L,hL⟩)
  · exact resultant_zero_last hd hf hz
  exact (frame_iff hd hf L).mpr hL

end AlgebraicLifting.Resultants
