import BrauerManinLifting.Affine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Bundle
open Module Submodule
variable {E I : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype I]

/-- One extra constant place supplies the offset b. -/
def images (b : E) (row : I → E) : Set E :=
  {t | ∃ x : I → E, (∀ i, x i = 0 ∨ x i = row i) ∧ b + ∑ i, x i = t}

theorem binary_line (x y : E) : x ∈ (ZMod 2) ∙ y ↔ x = 0 ∨ x = y := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact ⟨0,zero_smul _ _⟩
  · exact ⟨1,one_smul _ _⟩

theorem membership (b : E) (row : I → E) (t : E) :
    t ∈ images b row ↔ t-b ∈ span (ZMod 2) (Set.range row) := by
  rw [span_range_eq_iSup]
  have h := Affine.translate (fun _ : I => (0:E)) (fun i => (ZMod 2) ∙ row i) (t-b)
  simp only [Finset.sum_const_zero,sub_zero] at h
  rw [← h]
  simp only [Affine.totals,images,Set.mem_ofPred_eq,sub_zero,binary_line,
    eq_sub_iff_add_eq,add_comm b]

theorem obstruction (b : E) (row : I → E) :
    0 ∉ images b row ↔ b ∉ span (ZMod 2) (Set.range row) := by
  simp [membership]

theorem rank_choice (m r : ℕ) (le : r ≤ m) (blocked : Prop) (proper : blocked → r < m) :
    ∃ (b : Fin m → ZMod 2) (row : Fin r → Fin m → ZMod 2),
      finrank (ZMod 2) ↥(span (ZMod 2) (Set.range row)) = r ∧
      (0 ∉ images b row ↔ blocked) := by
  classical
  let B := Pi.basisFun (ZMod 2) (Fin m)
  let e := Fin.castLEEmb le
  let row := B ∘ e
  have d : finrank (ZMod 2) ↥(span (ZMod 2) (Set.range row)) = r := by
    rw [finrank_span_eq_card (B.linearIndependent.comp e e.injective),Fintype.card_fin]
  by_cases h : blocked
  · have ne : span (ZMod 2) (Set.range row) ≠ ⊤ := by
      intro he
      rw [he,finrank_top,finrank_pi,Fintype.card_fin] at d
      exact (proper h).ne d.symm
    obtain ⟨b,hb⟩ : ∃ b, b ∉ span (ZMod 2) (Set.range row) := by
      by_contra! all
      exact ne (top_unique fun x _ => all x)
    exact ⟨b,row,d,by rw [obstruction]; exact iff_of_true hb h⟩
  exact ⟨0,row,d,by simp [obstruction,h]⟩

/-- A determinant lower bound certifies the exact span in its host space. -/
theorem matrix_choice [DecidableEq I] (M : Matrix I I (ZMod 2)) (nz : M.det ≠ 0)
    (embed : (I → ZMod 2) →ₗ[ZMod 2] E) (inj : Function.Injective embed) (b : E) :
    finrank (ZMod 2) ↥(span (ZMod 2) (Set.range (embed ∘ M.row))) = Fintype.card I ∧
    (0 ∉ images b (embed ∘ M.row) ↔ b ∉ LinearMap.range embed) := by
  have hs := Matrix.linearIndependent_rows_of_det_ne_zero nz
  have d := finrank_span_eq_card (hs.map' embed (LinearMap.ker_eq_bot.mpr inj))
  refine ⟨d,?_⟩
  have eq : span (ZMod 2) (Set.range (embed ∘ M.row)) = LinearMap.range embed := by
    apply eq_of_le_of_finrank_eq
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_range_self _ _
    rw [d,LinearMap.finrank_range_of_inj inj,finrank_pi]
  rw [obstruction,eq]

/-- One affine chart for the degree two pullback. -/
def factor {K : Type} [Field K] (a b c u v : K) := (a*u+b*v)^2+c*(u+v)^2

theorem discs {K : Type} [Field K] (a b c u v : K)
    (pr : u ≠ 0 ∨ v ≠ 0) (disjoint : u*v = 0) :
    u+v ≠ 0 ∧ (factor a b c u v / (u+v)^2 = a^2+c ∨
      factor a b c u v / (u+v)^2 = b^2+c) := by
  rcases mul_eq_zero.mp disjoint with h|h
  · subst u
    have n := pr.resolve_left (by simp)
    rw [zero_add]
    exact ⟨n,.inr ((div_eq_iff (pow_ne_zero 2 n)).mpr (by unfold factor; ring))⟩
  subst v
  have n := pr.resolve_right (by simp)
  rw [add_zero]
  exact ⟨n,.inl ((div_eq_iff (pow_ne_zero 2 n)).mpr (by unfold factor; ring))⟩

theorem no_collision {K : Type} [Field K] (a b c d u v : K)
    (ab : a ≠ b) (cd : c ≠ d) (pr : u ≠ 0 ∨ v ≠ 0)
    (x : factor a b c u v = 0) (y : factor a b d u v = 0) : False := by
  unfold factor at x y
  have h : (c-d)*(u+v)^2 = 0 := by linear_combination x-y
  have g := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr cd)
  have zero : u+v = 0 := by_contra fun ne => pow_ne_zero 2 ne g
  rw [g,mul_zero,add_zero] at x
  have lin : a*u+b*v = 0 := by_contra fun ne => pow_ne_zero 2 ne x
  have k : (a-b)*u = 0 := by linear_combination lin-b*zero
  have z := (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ab)
  exact pr.elim (fun ne => ne z) (fun ne => ne (by simpa [z] using zero))

end Bundle

end BrauerManinLifting
