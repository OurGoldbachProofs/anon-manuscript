import AlgebraicLifting.HStar.TileRows
import AlgebraicLifting.HStar.Numerator

/-! Homogenized normals, affine barycentric reconstruction and maximizing cones. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open AlgebraicLifting.LogConcave LogConcave.Fan Filter Topology
variable {d : ℕ} {α : Type}

/-- A lifted lattice point defines the objective evaluating its affine minorants. -/
def tilt (a : Fin d → ℝ) : Space (Fin d) →ₗ[ℝ] U d where
  toFun p := p.1 • LinearMap.proj 0 +
    ∑ j : Fin d, (p.2 j - p.1 * a j) • LinearMap.proj j.succ
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,add_sub_add_comm,add_smul,
      sum_add_distrib]
    abel
  map_smul' t p := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_assoc,
      ← mul_sub,smul_add,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem tilt_height (a : Fin d → ℝ) (p : Space (Fin d)) :
    tilt a p (Pi.single 0 1) = p.1 := by
  simp [tilt,LinearMap.sum_apply]

theorem tilt_axis (a : Fin d → ℝ) (p : Space (Fin d)) (k : Fin d) :
    tilt a p (Pi.single k.succ 1) = p.2 k - p.1 * a k := by
  simp [tilt,LinearMap.sum_apply,Pi.single_apply,Ne.symm (Fin.succ_ne_zero k)]

theorem tilt_injective (a : Fin d → ℝ) : Function.Injective (tilt a) := by
  intro p q h
  have hh : p.1 = q.1 := by rw [← tilt_height a p,h,tilt_height]
  refine Prod.ext hh (funext fun k => ?_)
  have he : tilt a p (Pi.single k.succ 1) = tilt a q (Pi.single k.succ 1) := by rw [h]
  rw [tilt_axis,tilt_axis,hh] at he
  exact sub_left_injective he

variable {v : α → Fin d → ℝ} {o : α}

namespace Cap
variable [Fintype α] [DecidableEq α] (B : Cap v o) {x : V d}

omit [DecidableEq α] [Fintype α] in
theorem tilt_point (i : α) : tilt (v o) (1,v i) = B.D.L (some i) := by
  simp [B.rows,tilt,capRows]

omit [DecidableEq α] [Fintype α] in
theorem tilt_center : tilt (v o) (1,v o) = -B.D.L none := by
  simp [B.rows,tilt,capRows]

theorem tilt_sum (hx : x ∈ (B.D.K B.h).extremePoints ℝ) (p : Space (Fin d)) :
    p + (if none ∈ B.marks x then tilt (v o) p (B.dualRow x none) else 0) • ((1 : ℝ),v o) =
      ∑ i ∈ (B.marks x).erase none, tilt (v o) p (B.dualRow x i) • ((1 : ℝ),v (i.getD o)) := by
  apply tilt_injective (v o)
  rw [map_add,map_smul,B.tilt_center,map_sum]
  have he (i : Option α) (hi : i ∈ (B.marks x).erase none) :
      tilt (v o) (1,v (i.getD o)) = B.D.L i := by
    cases i with
    | none => exact ((mem_erase.mp hi).1 rfl).elim
    | some j => exact B.tilt_point j
  have h : (∑ i ∈ (B.marks x).erase none,
      tilt (v o) (tilt (v o) p (B.dualRow x i) • ((1 : ℝ),v (i.getD o)))) =
      ∑ i ∈ (B.marks x).erase none, tilt (v o) p (B.dualRow x i) • B.D.L i := by
    exact sum_congr rfl fun i hi => by rw [map_smul,he i hi]
  rw [h]
  apply LinearMap.ext
  intro y
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul,
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  let q := tilt (v o) p
  have hm : q y = ∑ i ∈ B.marks x, q (B.dualRow x i) * B.D.L i y :=
    (B.dual_sum hx q y).trans (sum_congr rfl fun _ _ => mul_comm _ _)
  by_cases hn : none ∈ B.marks x
  · rw [← sum_erase_add _ _ hn] at hm
    rw [ite_eq_left hn,mul_neg,← sub_eq_add_neg]
    exact sub_eq_of_eq_add hm
  rw [ite_eq_right hn,zero_mul,add_zero,erase_eq_of_notMem hn]
  exact hm

theorem normal_coeff (hx : x ∈ (B.D.K B.h).extremePoints ℝ) {q : U d}
    (hm : ∀ y ∈ B.D.K B.h, q y ≤ q x) (i : Option α) :
    0 ≤ q (B.dualRow x i) := by
  have hv (j) (hj : j ∈ active B.D.L B.h x) : B.D.L j (-B.dualRow x i) ≤ 0 := by
    rw [map_neg,B.dual_delta hx hj]
    split <;> norm_num
  obtain ⟨r,hr,hr'⟩ := ((feasible_direction hx.1 _ hv).and self_mem_nhdsWithin).exists
  have he := hm _ hr
  rw [map_add,map_smul,map_neg,smul_eq_mul,mul_neg,← sub_eq_add_neg,sub_le_self_iff] at he
  exact nonneg_of_mul_nonneg_right he (show 0 < r from hr')

theorem strict_normal (hx : x ∈ (B.D.K B.h).extremePoints ℝ) {q : U d}
    (hp : ∀ i ∈ B.marks x, 0 < q (B.dualRow x i))
    {y : V d} (hy : y ∈ B.D.K B.h) (hne : y ≠ x) : q y < q x := by
  have hs (i) (hi : i ∈ B.marks x) : B.D.L i y ≤ B.D.L i x :=
    (hy i).trans (Eq.ge ((B.mem_marks _ _).mp hi))
  have ht : ∃ i ∈ B.marks x, B.D.L i y < B.D.L i x := by
    by_contra! h
    apply hne
    apply (simple B.mem hx).1
    funext i
    have hi := (B.mem_marks _ _).mpr i.property
    exact le_antisymm (hs _ hi) (h _ hi)
  rw [B.dual_sum hx q y,B.dual_sum hx q x]
  obtain ⟨i,hi,he⟩ := ht
  exact sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_right (hs j hj) (hp j hj).le)
    ⟨i,hi,mul_lt_mul_of_pos_right he (hp i hi)⟩

end Cap

end AlgebraicLifting.HStar
