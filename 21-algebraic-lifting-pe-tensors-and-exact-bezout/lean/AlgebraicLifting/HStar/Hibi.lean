import AlgebraicLifting.HStar.HessianTest
import AlgebraicLifting.HStar.CapConstruction
import AlgebraicLifting.HStar.TileBound
import AlgebraicLifting.LogConcave.PolarAssembly
import AlgebraicLifting.LogConcave.KernelPropagation

/-! Hibi's lower bound. Each degree of the Ehrhart numerator dominates
the dimension of the corresponding space of tests. On an interior facet
the test kernel acts by translation. These translations glue across the
upper vertices, which leaves at most d+1 parameters on the lattice points. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

open Ehrhart

theorem Cap.count_layer {n : ℕ} {v : α → Fin (n+2) → ℝ} {o : α} [Fintype α] [DecidableEq α]
    (B : Cap v o) {q : U (n+2)} (ht : B.transverse q) (hd : B.downward q)
    {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ n+1) :
    Fintype.card α ≤ (B.layer q k).card + (n+2+1) := by
  obtain ⟨p⟩ := chamberPolar B.D ⟨B.h,B.mem⟩
  obtain ⟨I,hk,hz,hj,hf⟩ := Cap.test_set k hl hu
  rw [← hk]
  apply Cap.layer_rank p hd ht hz hj
  intro w hw
  apply B.glue w
  intro i hi
  exact p.facet_rigid (some i) B.mem (p.propagate_kernel (some i) B.mem
    (Cap.hessian_zero p hz hf hw i hi))

theorem hibi_full {n : ℕ} {P : Set (Fin (n+2) → ℝ)}
    (hp : IntegralHull P) (hP : (interior P).Nonempty) (hi : 0 < count (interior P) 1)
    {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ n+1) :
    (hStar P).coeff 1 ≤ (hStar P).coeff k := by
  classical
  obtain ⟨β,_,w,o,hw,he,ho,hc⟩ := tile_points hp hi
  have hv : Injective (embedZ ∘ w) := by
    intro a b h
    apply hw
    funext j
    exact_mod_cast (show (w a j : ℝ) = (w b j : ℝ) from congrFun h j)
  rw [he] at ho
  obtain ⟨B⟩ := Cap.nonempty (o := o) hv ho
  obtain ⟨q,ht,hd,hs⟩ := tile_bound B ho
  have hn := B.count_layer ht hd hl hu
  rw [hc] at hn
  have hdim : dim P = n+2 := by
    rw [full_dim _ hP, Fintype.card_fin]
    rw [he]
    exact convex_convexHull _ _
  rw [coeff_one hp (hP.mono interior_subset), hdim, he]
  refine le_trans ?_ (hs k)
  rw [← he, sub_le_iff_le_add]
  exact_mod_cast hn

/-- The middle-coefficient lower bound for arbitrary nonempty lattice
polytopes with a relative interior lattice point. -/
theorem hibi_lower_bound {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}
    (hp : IntegralHull P) (hi : 0 < count (intrinsicInterior ℝ P) 1)
    {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ dim P - 1) :
    (hStar P).coeff 1 ≤ (hStar P).coeff k := by
  obtain ⟨Q,hq,hne,eq,ht⟩ := tile_chart hp (interior_nonempty hi)
  rw [eq]
  rw [ht 1 one_pos] at hi
  generalize dim P = d at hu Q hq hne hi ⊢
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  exact hibi_full hq hne hi hl (by omega)

end AlgebraicLifting.HStar
