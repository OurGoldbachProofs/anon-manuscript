import AlgebraicLifting.StapledonAll.Series
import AlgebraicLifting.HStar.Degree

/-! Existence of a central cover with exactly the original boundary
lattice points and one lattice point at the codegree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

open HStar.Cap Filter Topology

namespace Cover
variable {d l : ℕ} {P : Set (Fin d → ℝ)}

theorem first_inside (hp : IntegralHull P) (hf : (interior P).Nonempty)
    (hl : 0 < l) (h : dim P + 1 ≤ (hStar P).natDegree + l) :
    ∃ x : Fin d → ℤ, embedZ x ∈ interior ((l:ℝ) • P) := by
  have hne := hf.mono interior_subset
  have he := (interior_iff hp hne hl).mpr h
  have hq := scale_hull hp l
  have hqf : (interior ((l:ℝ) • P)).Nonempty := by
    rw [interior_smul₀ (Nat.cast_ne_zero.mpr hl.ne')]
    exact hf.smul_set
  have hh := (ambient hq hqf).1.reflection 1 (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel,HStar.coeff_top hq hne.smul_set] at hh
  simp [openSeries,PowerSeries.coeff_one_mul] at hh
  rw [←hh,count_one] at he
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp he).1
  exact ⟨x,hx⟩

theorem choose_direction {α : Type} [Fintype α] {w : α → Fin d → ℤ} {o : α}
    (B : Cap (embedZ ∘ w) o) (c : ∀ x : B.roof, B.marks x.val)
    (hv : ∀ x, (B.tile x).vertices (c x) = w o) :
    ∃ q, (start B).direction q ∧ B.downward (tilt (embedZ (w o)) q) ∧
      ∀ x : B.roof, 0 < (B.tile x).coord q (c x) := by
  let O := HStarV7.vertex (w o)
  let S := {q : Space (Fin d) | q ∈ interior (cone (liftMap (embedZ ∘ w))) ∧
    0 < q.1 ∧ B.downward (tilt (embedZ (w o)) q) ∧
    ∀ x : B.roof, 0 < (B.tile x).coord q (c x)}
  have hi : O ∈ interior (cone (liftMap (embedZ ∘ w))) := by
    rw [show O = ((1 : ℝ),embedZ (w o)) from rfl,cone_open_slice _ one_pos,one_smul]
    exact B.centre_mem
  have ht : {q : Space (Fin d) | 0 < q.1} ∈ 𝓝 O :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < 1 from one_pos)
  have hc : ∀ᶠ p in 𝓝 O, ∀ x : B.roof, 0 < (B.tile x).coord p (c x) := by
    apply eventually_all.mpr
    intro x
    have h := (continuous_apply (c x)).comp
      (B.tile x).coord.toLinearMap.continuous_of_finiteDimensional
    exact (h.tendsto O).eventually (lt_mem_nhds (show 0 < (B.tile x).coord O (c x) by
      rw [show O = HStarV7.vertex (w o) from rfl,←hv x,barycentric,ite_eq_left rfl]; exact one_pos))
  have hs : O ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hi,ht,B.bottom_open,hc] with p hp hp' hb h'
    exact ⟨hp,hp',hb,h'⟩
  obtain ⟨q,hq,hg⟩ := (start B).perturb S ⟨_,hs⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := interior_subset hq
  exact ⟨q,⟨h₁,h₂,hg⟩,h₃,h₄⟩

theorem of_points {α : Type} [Fintype α] {w : α → Fin d → ℤ} {o : α}
    (hl : 0 < l) (he : HStarV7.poly w = (l:ℝ) • P) (hc : Fintype.card α = count P 1 + 1)
    (hv : Function.Injective (embedZ ∘ w)) (hi : ∀ i, marked w (w i) ↔ i = o)
    (hw : ∀ i, i ≠ o → ∃ z, l • z = w i) : Nonempty (Cover P l) := by
  obtain ⟨B⟩ := Cap.nonempty (o := o) hv ((hi o).mpr rfl)
  choose c hu hm using central_mark B hi
  obtain ⟨q,hq,hd,hpos⟩ := choose_direction B c hu
  refine ⟨⟨α,w,o,B,hl,he,hc,c,hu,?_,q,hq,hpos,hd⟩⟩
  intro x i hi'
  apply hw (i.val.getD o)
  intro e
  exact hi' ((hm x i).mp ((hi _).mpr e))

theorem exists_cover (hp : IntegralHull P) (hf : (interior P).Nonempty)
    (hi : count (interior P) 1 = 0) (hl : 0 < l)
    (h : dim P + 1 ≤ (hStar P).natDegree + l) : Nonempty (Cover P l) := by
  obtain ⟨x,hx⟩ := first_inside hp hf hl h
  have hc : IsCompact P := by
    obtain ⟨V,hv,rfl⟩ := hp
    exact (hv.image _).isCompact_convexHull ℝ
  let A := embedZ ⁻¹' P
  let _ := (grid_finite hc).fintype
  let w : Option A → Fin d → ℤ := fun i => i.elim x (fun z => l • z.val)
  have hw (i : A) : embedZ (w (some i)) = (l:ℝ) • embedZ i.val := by
    ext; simp [w,embedGrid,nsmul_eq_mul]
  have he : HStarV7.poly w = (l:ℝ) • P := by
    have hh : (l:ℝ) • P = convexHull ℝ ((l:ℝ) • (embedZ '' A)) := by
      rw [convexHull_smul,show convexHull ℝ (embedZ '' A) = P from all_lattice hp]
    apply Set.Subset.antisymm
    · apply convexHull_min
      · rintro _ ⟨_|i,rfl⟩
        · exact interior_subset hx
        rw [Function.comp_apply,hw]
        exact Set.smul_mem_smul_set i.property
      rw [hh]
      exact convex_convexHull _ _
    rw [hh]
    apply convexHull_mono
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨some ⟨z,hz⟩,hw _⟩
  have hn (i : A) : embedZ (w (some i)) ∉ interior ((l:ℝ) • P) := by
    rw [interior_smul₀ (Nat.cast_ne_zero.mpr hl.ne'),hw]
    rintro ⟨z,hz,e⟩
    have ht : z = embedZ i.val :=
      smul_right_injective (Fin d → ℝ) (by positivity : (l:ℝ) ≠ 0) e
    rw [ht] at hz
    rw [count_one,Nat.card_coe_set_eq] at hi
    have ha := (grid_finite hc).subset (Set.preimage_mono
      (interior_subset (s := P)))
    exact ((Set.ncard_pos ha).mpr ⟨i.val,hz⟩).ne' hi
  refine of_points (o := none) hl he ?_ ?_ ?_ ?_
  · rw [Fintype.card_option,count_one,Nat.card_eq_fintype_card]
  · rintro (_|i) (_|j) eq
    · rfl
    · exact (hn j ((show embedZ x = embedZ (w (some j)) from eq) ▸ hx)).elim
    · exact (hn i ((show embedZ x = embedZ (w (some i)) from eq.symm) ▸ hx)).elim
    rw [Function.comp_apply,Function.comp_apply,hw,hw] at eq
    have hz := smul_right_injective (Fin d → ℝ) (by positivity : (l:ℝ) ≠ 0) eq
    exact congrArg some (Subtype.ext (funext fun k =>
      Int.cast_injective (α := ℝ) (congrFun hz k)))
  · rintro (_|i)
    · exact iff_of_true (by rw [marked,he]; exact hx) rfl
    exact iff_of_false (by rw [marked,he]; exact hn i) (by simp)
  rintro (_|i) h'
  · exact (h' rfl).elim
  exact ⟨_,rfl⟩

end Cover
end AlgebraicLifting.StapledonAll
