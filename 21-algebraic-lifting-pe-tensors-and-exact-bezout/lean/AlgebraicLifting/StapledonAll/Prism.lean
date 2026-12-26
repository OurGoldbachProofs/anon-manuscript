import AlgebraicLifting.StapledonAll.Triangle

/-! Two columns give a Lawrence prism. The normalization orders the lengths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll

open HStarV7 Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise

def lawrence (p q : ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0,0),(0,1),((p:ℝ),0),((q:ℝ),1)}

def twoDelta := rightTriangle 2 2

theorem twoDelta_mem (x y : ℝ) :
    (x,y) ∈ twoDelta.body ↔ 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 2 := by
  rw [twoDelta,triangle_mem (by decide) (by decide)]
  norm_num
  intro _ _
  constructor <;> intro h <;> linarith

theorem twoDelta_count : count twoDelta.body = 6 := by
  let T : Finset (ℤ × ℤ) := {(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)}
  have e : lattice twoDelta.body = (T : Set _) := by
    ext ⟨x,y⟩
    change ((x:ℝ),(y:ℝ)) ∈ twoDelta.body ↔ _
    rw [twoDelta_mem]
    simp only [T,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    norm_cast
    omega
  rw [count,e,Set.ncard_coe_finset]
  decide +kernel

theorem vertical {S : Set (ℝ × ℝ)} (hc : Convex ℝ S) {p x y : ℝ}
    (h₁ : (x,0) ∈ S) (h₂ : (x,p) ∈ S) (hy : 0 ≤ y) (hy' : y ≤ p) : (x,y) ∈ S := by
  obtain ⟨s,t,hs,ht,hst,he⟩ := (segment_eq_Icc (hy.trans hy')).symm.subset ⟨hy,hy'⟩
  have h := fiber_mix hc h₁ h₂ hs ht hst
  rw [←add_mul,hst,one_mul] at h
  exact he ▸ h

theorem horizontal {S : Set (ℝ × ℝ)} (hc : Convex ℝ S) {p x y : ℝ}
    (h₁ : (0,x) ∈ S) (h₂ : (p,x) ∈ S) (hy : 0 ≤ y) (hy' : y ≤ p) : (y,x) ∈ S := by
  obtain ⟨s,t,hs,ht,hst,he⟩ := (segment_eq_Icc (hy.trans hy')).symm.subset ⟨hy,hy'⟩
  have h := fiber_mix hc h₁ h₂ hs ht hst
  rw [←add_mul,hst,one_mul] at h
  exact he ▸ h

theorem lawrence_count (p q : ℕ) : count (lawrence p q) = p+q+2 := by
  let C := {z : ℝ × ℝ | (0 ≤ z.2 ∧ z.2 ≤ 1) ∧ 0 ≤ z.1 ∧ z.1 ≤ (1-z.2)*p+z.2*q}
  have hC : Convex ℝ C := by
    rintro ⟨a,b⟩ ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨c,d⟩ ⟨⟨h₅,h₆⟩,h₇,h₈⟩ s t hs ht he
    change (0 ≤ s*b+t*d ∧ s*b+t*d ≤ 1) ∧ 0 ≤ s*a+t*c ∧
      s*a+t*c ≤ (1-(s*b+t*d))*p+(s*b+t*d)*q
    exact ⟨⟨add_nonneg (mul_nonneg hs h₁) (mul_nonneg ht h₅),
      by linarith [mul_le_mul_of_nonneg_left h₂ hs,mul_le_mul_of_nonneg_left h₆ ht]⟩,
      add_nonneg (mul_nonneg hs h₃) (mul_nonneg ht h₇),by
        dsimp only at h₄ h₈
        linarith only [mul_le_mul_of_nonneg_left h₄ hs,mul_le_mul_of_nonneg_left h₈ ht,
          congrArg (fun z : ℝ => z*p) he]⟩
  have hc : lawrence p q ⊆ C := by
    apply convexHull_min _ hC
    simp [Set.insert_subset_iff,C]
  have hull (z : ℝ × ℝ) (hz : z ∈ ({(0,0),(0,1),((p:ℝ),0),((q:ℝ),1)} : Set _)) :
      z ∈ lawrence p q := subset_convexHull _ _ hz
  let I (n : ℕ) (i : ℤ) := (fun x : ℤ => (x,i)) '' Set.Icc 0 (n:ℤ)
  have eq : lattice (lawrence p q) = I p 0 ∪ I q 1 := by
    ext ⟨x,y⟩
    change ((x:ℝ),(y:ℝ)) ∈ lawrence p q ↔ _
    constructor
    · intro h
      have h' := hc h
      simp only [C,Set.mem_ofPred_eq] at h'
      have he : y = 0 ∨ y = 1 := by
        have hh : 0 ≤ y ∧ y ≤ 1 := by exact_mod_cast h'.1
        omega
      rcases he with rfl|rfl
      · left
        refine ⟨x,?_,rfl⟩
        simp at h'
        exact_mod_cast h'
      right
      refine ⟨x,?_,rfl⟩
      simp at h'
      exact_mod_cast h'
    rintro (⟨z,hz,he⟩|⟨z,hz,he⟩) <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    · rw [Int.cast_zero]
      exact horizontal (p := p) (convex_convexHull _ _) (hull _ (by simp)) (hull _ (by simp))
        (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
    rw [Int.cast_one]
    exact horizontal (p := q) (convex_convexHull _ _) (hull _ (by simp)) (hull _ (by simp))
      (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
  have card (n : ℕ) (i : ℤ) : (I n i).ncard = n+1 := by
    rw [show I n i = _ from rfl,Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      ←Finset.coe_Icc,Set.ncard_coe_finset,Int.card_Icc]
    omega
  have hd : Disjoint (I p 0) (I q 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact one_ne_zero (Prod.mk.inj he).2
  rw [count,eq,Set.ncard_union_eq hd ((Set.finite_Icc ..).image _) ((Set.finite_Icc ..).image _),
    card,card]
  omega

end AlgebraicLifting.StapledonAll
