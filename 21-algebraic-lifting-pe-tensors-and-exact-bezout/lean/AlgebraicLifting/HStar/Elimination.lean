import AlgebraicLifting.HStar.StandardRows

/-! Elimination by the translation relations of the volume polynomial.
In each degree we need at most one generator per vertex with the specified
number of open walls. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

namespace Cap
variable {v : α → Fin d → ℝ} {o : α} [Fintype α] [DecidableEq α]
variable {B : Cap v o} {q : U d}

variable {I : Finset (Idx d)} {x : V d}

theorem relation (p : ChamberPolar B.D) (a : Word d α) {j : Idx d} (hj : j ∈ I)
    (t : V d) :
    ∑ i, B.D.L i t • entry p I (atoms (update a j i)) = 0 := by
  have he (i) : atoms (update a j i) = update (atoms a) j (atom i) := by
    funext k
    by_cases h : k = j <;> simp [h, atoms]
  simp_rw [he]
  rw [← entry_expand p hj (atoms a) (fun i => B.D.L i t)]
  funext W
  unfold entry
  rw [show I.piecewise (update (atoms a) j (fun i => B.D.L i t)) W.val =
      update (I.piecewise (atoms a) W.val) j (fun i => B.D.L i t) by
    funext k; by_cases h : k = j <;> simp [piecewise, h, hj]]
  exact p.translate _ _ _

theorem reduce_word (p : ChamberPolar B.D) (a : Word d α) (hx : x ∈ B.roof)
    (ha : ∀ k ∈ I, a k ∈ active B.D.L B.h x)
    {j : Idx d} (hj : j ∈ I) (hn : entry p I (atoms a) ∉ rowSpace p I q) :
    ∃ i ∉ active B.D.L B.h x, entry p I (atoms (update a j i)) ∉ rowSpace p I q := by
  by_contra! h
  apply hn
  let t := B.dualRow x (a j)
  let f := fun i => B.D.L i t • entry p I (atoms (update a j i))
  have he : (∑ i ∈ univ.erase (a j), f i) ∈ rowSpace p I q := by
    apply Submodule.sum_mem
    intro i hi
    by_cases e : i ∈ active B.D.L B.h x
    · have hz : B.D.L i t = 0 := by
        rw [show B.D.L i t = _ from B.dual_delta ((B.mem_roof _).mp hx).1 e (a j),
          ite_eq_right (mem_erase.mp hi).1]
      simp [f,hz]
    exact Submodule.smul_mem _ _ (h i e)
  rw [sum_erase_eq_sub (mem_univ _), show ∑ i, f i = 0 from relation p a hj t, zero_sub] at he
  have ht : B.D.L (a j) t = 1 := by
    exact (B.dual_delta ((B.mem_roof _).mp hx).1 (ha j hj) _).trans (by simp)
  simpa [f,ht] using he

theorem straighten (p : ChamberPolar B.D) (hd : B.downward q) (ht : B.transverse q)
    (hz : 0 ∉ I) (a : Word d α) : entry p I (atoms a) ∈ rowSpace p I q := by
  classical
  let Bad := fun x => ∃ b : Word d α, entry p I (atoms b) ∉ rowSpace p I q ∧
    (∀ j ∈ I, b j ∈ active B.D.L B.h x) ∧ B.negative q x ⊆ I.image b
  have find (b) (h : entry p I (atoms b) ∉ rowSpace p I q) :
      ∃ y ∈ B.roof, (∀ j ∈ I, b j ∈ active B.D.L B.h y) ∧ B.negative q y ⊆ I.image b :=
    located p hd hz b (fun e => h (e.symm ▸ (rowSpace p I q).zero_mem))
  by_contra h
  obtain ⟨z,hz',ha⟩ := find a h
  obtain ⟨x,hx,hmin⟩ := exists_min_image (B.roof.filter Bad) q
    ⟨z,mem_filter.mpr ⟨hz',a,h,ha⟩⟩
  obtain ⟨hx',b,hb,hact,hsub⟩ := mem_filter.mp hx
  obtain ⟨j,hj,hs⟩ := removable p b hx' hsub hb
  obtain ⟨i,hi,hbad⟩ := reduce_word p b hx' hact hj hb
  obtain ⟨y,hy,hy',hy''⟩ := find _ hbad
  have hyi : i ∈ active B.D.L B.h y := by simpa using hy' j hj
  apply (hmin y (mem_filter.mpr ⟨hy,_,hbad,hy',hy''⟩)).not_gt
  refine lower_vertex ht hx' ((B.mem_roof _).mp hy).1.1 ?_
    (fun e => hi (e ▸ hyi))
  intro k hk
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (hs hk)
  have h' := hy' r (mem_erase.mp hr).2
  rwa [update_of_ne (mem_erase.mp hr).1] at h'

end Cap
end AlgebraicLifting.HStar
