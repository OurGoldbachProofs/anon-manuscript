import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
open Module LinearMap
variable {F : Type} [Field F]
noncomputable section
variable {V : Type} [AddCommGroup V] [Module F V]
local notation "Forms" => LinearMap.BilinForm F V

lemma skew (B : Forms) (h : ∀ x, B x x = 0) (x y : V) : B x y = -B y x := by
  have e := h (x+y)
  simp only [map_add, LinearMap.add_apply,h,zero_add,add_zero] at e
  exact eq_neg_of_add_eq_zero_right e

lemma swap_zero (B : Forms) (h : ∀ x, B x x = 0) {x y : V} (e : B x y = 0) :
    B y x = 0 := by rw [skew B h y x,e,neg_zero]

lemma hyperplane [FiniteDimensional F V] (S : Submodule F V) (f : V →ₗ[F] F)
    (hf : ¬ S ≤ ker f) : finrank F ↥(S ⊓ ker f) + 1 = finrank F S := by
  have he : (S ⊓ ker f) < S := lt_of_le_not_ge inf_le_left
    (fun h => hf (h.trans inf_le_right))
  have h := Submodule.finrank_lt_finrank_of_lt he
  have a := Submodule.finrank_sup_add_finrank_inf_eq S (ker f)
  have b := (S ⊔ ker f).finrank_le
  have c := f.finrank_range_add_finrank_ker
  have d := (range f).finrank_le
  rw [finrank_self] at d
  omega

def rad (B : Forms) (K : Submodule F V) := K ⊓ B.orthogonal K
def Alt (B : Forms) : Prop := ∀ x, B x x = 0

lemma smaller {B : Forms} (alt : Alt B) {K : Submodule F V}
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : B x y = 1) :
    rad B (K ⊓ ker (B x)) = rad B K ⊔ F ∙ x := by
  let H := K ⊓ ker (B x)
  have xx : x ∈ rad B H :=
    ⟨⟨hx,alt x⟩, BilinForm.mem_orthogonal_iff.mpr fun z hz => swap_zero B alt hz.2⟩
  apply le_antisymm
  · intro z hz
    let c := -B y z
    refine Submodule.mem_sup.mpr ⟨z - c • x, ⟨K.sub_mem hz.1.1 (K.smul_mem _ hx), ?_⟩,
      c • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), sub_add_cancel _ _⟩
    apply BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    have h : u - B x u • y ∈ H :=
      ⟨K.sub_mem hu (K.smul_mem _ hy), mem_ker.mpr (by simp [hxy])⟩
    have e := BilinForm.mem_orthogonal_iff.mp hz.2 _ h
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e
    rw [map_sub,map_smul,smul_eq_mul,skew B alt u x]
    simp only [c,neg_mul_neg,mul_comm (B y z)]
    exact e
  · apply sup_le _ (Submodule.span_le.mpr (by rintro _ (rfl : _ = x); exact xx))
    intro z hz
    exact ⟨⟨hz.1, BilinForm.mem_orthogonal_iff.mp hz.2 _ hx⟩,
      BilinForm.orthogonal_le (show H ≤ K from inf_le_left) hz.2⟩

variable [FiniteDimensional F V]

theorem alternating_rank {B : Forms} (alt : Alt B) (K : Submodule F V) :
    ∃ b : ℕ, finrank F K = finrank F (rad B K) + 2*b := by
  by_cases e : K ≤ B.orthogonal K
  · exact ⟨0,by rw [rad,inf_eq_left.mpr e]; simp⟩
  obtain ⟨x,hx,h⟩ := IsConcreteLE.not_le_iff_exists.mp e
  rw [BilinForm.mem_orthogonal_iff] at h
  push Not at h
  obtain ⟨y,hy,h⟩ := h
  have ne : B x y ≠ 0 := fun e => h (swap_zero B alt e)
  have hxy : B x ((B x y)⁻¹ • y) = 1 := by simp [ne]
  have out : x ∉ rad B K := fun z => h (BilinForm.mem_orthogonal_iff.mp z.2 y hy)
  have d : finrank F ↥(K ⊓ ker (B x)) + 1 = finrank F K := hyperplane K (B x) (fun he => h (swap_zero B alt (mem_ker.mp (he hy))))
  obtain ⟨b,hb⟩ := alternating_rank alt (K ⊓ ker (B x))
  rw [smaller alt hx (K.smul_mem _ hy) hxy, Submodule.finrank_sup_span_singleton out] at hb
  exact ⟨b+1, by omega⟩
termination_by finrank F K
decreasing_by omega

def rk (B : Forms) := finrank F (range B)

theorem even_rank {B : Forms} (h : Alt B) : ∃ b : ℕ, rk B = 2*b := by
  obtain ⟨b,hb⟩ := alternating_rank h ⊤
  have e : rad B ⊤ = ker B := by
    ext x
    simp only [rad, top_inf_eq, BilinForm.mem_orthogonal_iff, Submodule.mem_top,
      forall_const, mem_ker]
    exact ⟨fun a => LinearMap.ext fun y => swap_zero B h (a y),
      fun a y => swap_zero B h (DFunLike.congr_fun a y)⟩
  rw [e,finrank_top] at hb
  have a := B.finrank_range_add_finrank_ker
  exact ⟨b,by unfold rk; omega⟩

end
end HigherAndOddCasselsTate
