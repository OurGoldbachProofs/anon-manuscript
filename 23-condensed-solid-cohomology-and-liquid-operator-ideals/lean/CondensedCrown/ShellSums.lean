import CondensedCrown.ShellLine

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

/-- Upper interval vanishing isolates each fiber. -/
theorem isolate {D I : Type} [Fintype I] [Fintype D] [PartialOrder D]
    (g : I → D) (f : I → ℝ)
    (ht : ∀ s, (∑ i, if s ≤ g i then f i else 0) = 0) (s : D) :
    (∑ i, if g i = s then f i else 0) = 0 := by
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    have he (i : I) : (if s ≤ g i then f i else 0) =
        (if g i = s then f i else 0) +
        ∑ t : D, if s < t then (if g i = t then f i else 0) else 0 := by
      have hh : (∑ t : D, if s < t then (if g i = t then f i else 0) else 0) =
          if s < g i then f i else 0 := by
        rw [sum_eq_single (g i)]
        · simp
        · intro t _ ht'
          simp [Ne.symm ht']
        simp
      rw [hh]
      rcases eq_or_ne (g i) s with h|h
      · simp [h]
      simp only [h,↓reduceIte,zero_add,lt_iff_le_and_ne,ne_eq,Ne.symm h,not_false_eq_true,and_true]
    have hv := ht s
    simp_rw [he] at hv
    rw [sum_add_distrib] at hv
    have hz : (∑ i, ∑ t : D, if s < t then (if g i = t then f i else 0) else 0) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun t _ => ?_
      by_cases h : s < t
      · simpa only [h,↓reduceIte] using ih t h
      simp [h]
    rwa [hz,add_zero] at hv


variable {q l b : ℕ} [Fact q.Prime] {U Y : Type}
    [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]
variable [Fintype (U →ₗ[ZMod q] Y)]

def valAt (b : ℕ) (A : U →ₗ[ZMod q] Y) := weight q b (height A)

omit [Fintype Y] [Fintype U] [Fintype (U →ₗ[ZMod q] Y)] in
lemma base (b : ℕ) : valAt b (0 : U →ₗ[ZMod q] Y) = 1 := by rw [valAt,height,LinearMap.range_zero,finrank_bot,weight,prod_range_zero]

theorem proper_sum (hq : 3 ≤ q) (hu : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = b) (hb : l ≤ b)
    (S : Submodule (ZMod q) U) (hS : S ≠ ⊤) (A : U →ₗ[ZMod q] Y) :
    (∑ B : U →ₗ[ZMod q] Y, if S ≤ B.ker then valAt b (A+B) else 0) = 0 := by
  obtain ⟨v,_,hv⟩ := Set.exists_of_ssubset (show (S:Set U) ⊂ Set.univ from
    Set.ssubset_univ_iff.mpr (by intro h; exact hS (SetLike.coe_injective h)))
  obtain ⟨L,hv',hl⟩ := Submodule.exists_le_ker_of_notMem hv
  let w := (L v)⁻¹ • v
  have hw : L w = 1 := by simp [w,hv']
  let f (B : U →ₗ[ZMod q] Y) := if S ≤ B.ker then valAt b (A+B) else 0
  have hh (B : U →ₗ[ZMod q] Y) : (∑ y : Y, f (B + L.smulRight y)) = 0 := by
    have he (y : Y) : S ≤ (B + L.smulRight y).ker ↔ S ≤ B.ker := by
      constructor <;> intro h x hx <;>
        simpa only [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.smulRight_apply,
          LinearMap.mem_ker.mp (hl hx),zero_smul,add_zero] using h hx
    by_cases h : S ≤ B.ker
    · simpa only [f,he,h,↓reduceIte,← add_assoc,valAt] using balance hq hu hy hb (A+B) L w hw
    simp [f,he,h]
  have hi (y : Y) : ∑ B, f (B + L.smulRight y) = ∑ B, f B :=
    Equiv.sum_comp (Equiv.addRight (L.smulRight y)) f
  have hs : (∑ y : Y, ∑ B, f (B + L.smulRight y)) = ∑ _y : Y, ∑ B, f B :=
    sum_congr rfl (fun y _ => hi y)
  rw [sum_comm] at hs
  simp only [hh,sum_const_zero,sum_const,card_univ,nsmul_eq_mul] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (by positivity)

end CondensedCrown.Shell
