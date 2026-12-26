import AlgebraicLifting.StapledonAll.Strata

/-! Dilating space alone puts the rational centre and the integral
boundary vertices on a common grid. Its distinguished ray belongs to
every maximal cone, with a positive perturbation coordinate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

open HStar.Cap Filter Topology

structure Cover {d : ℕ} (P : Set (Fin d → ℝ)) (l : ℕ) where
  α : Type
  [fin : Fintype α]
  w : α → Fin d → ℤ
  o : α
  B : Cap (embedZ ∘ w) o
  pos : 0 < l
  shape : HStarV7.poly w = (l:ℝ) • P
  size : Fintype.card α = count P 1 + 1
  c : ∀ x : B.roof, B.marks x.val
  center : ∀ x, (B.tile x).vertices (c x) = w o
  rest : ∀ x i, i ≠ c x → ∃ z : Fin d → ℤ, l • z = (B.tile x).vertices i
  q : Space (Fin d)
  good : (start B).direction q
  up : ∀ x, 0 < (B.tile x).coord q (c x)
  down : B.downward (tilt (embedZ (w o)) q)

attribute [instance] Cover.fin

namespace Cover
variable {d l : ℕ} {P : Set (Fin d → ℝ)} (D : Cover P l)

def layer (x : D.B.roof) : Layer (D.B.marks x.val) (Fin d) l where
  F := D.B.tile x
  c := D.c x
  v := (D.B.tile x).coord D.q
  pos := D.pos
  good := D.good.2.2 x
  up := D.up x
  scaled := D.rest x

theorem period (x : D.B.roof) :
    (D.layer x).rows (fun r => (l:ℝ) ≤ r) = PowerSeries.X ^ l * (D.layer x).total := by
  apply (D.layer x).shift_series ((l:ℤ),D.w D.o) rfl
  intro i
  have he : castGrid (expand l ((l:ℤ),D.w D.o)) = (l:ℝ) • vertex (D.w D.o) := by
    ext <;> simp [expand,HStarV7.vertex,castGrid,embedGrid,nsmul_eq_mul]
  rw [Layer.u,he,map_smul,Pi.smul_apply,smul_eq_mul,←D.center x]
  change (l:ℝ)*(D.B.tile x).coord (vertex ((D.B.tile x).vertices (D.c x))) i =
    _
  rw [barycentric]
  by_cases h : i = D.c x <;> simp [layer,h]

def domain := cone (liftMap (embedZ ∘ D.w))

theorem origin : vertex (D.w D.o) ∈ interior D.domain := by
  rw [domain,HStarV7.vertex,cone_open_slice _ one_pos,one_smul]
  exact D.B.centre_mem

theorem coeff_origin (x : D.B.roof) (i : D.B.marks x.val) :
    (D.B.tile x).coord (vertex (D.w D.o)) i = if i = D.c x then 1 else 0 := by
  rw [←D.center x,barycentric]

theorem positive {p : Space (Fin d)} {x : D.B.roof}
    (h : (start D.B).assigned x D.q p) :
    0 < (D.B.tile x).coord p (D.c x) ↔ p ∈ interior D.domain ∧ 0 < p.1 := by
  let O := vertex (D.w D.o)
  let F := D.B.tile x
  let r := F.coord p (D.c x)
  have h₀ (j) : 0 ≤ F.coord p j := (h j).1
  constructor
  · intro hr
    have hz : p-r • O ∈ D.domain := by
      apply D.B.tile_contains x
      intro j
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        show O = _ from rfl,D.coeff_origin]
      split
      · rename_i he; subst j
        exact sub_nonneg.mpr (by rw [mul_one])
      rw [mul_zero,sub_zero]
      exact h₀ j
    have ht := cone_interior_add D.origin hz hr
    change p-r • O + r • O ∈ interior D.domain at ht
    rw [sub_add_cancel] at ht
    refine ⟨ht,?_⟩
    rw [←F.height]
    exact sum_pos' (fun i _ => h₀ i) ⟨_,mem_univ _,hr⟩
  rintro ⟨hp,hp'⟩
  have ht : Tendsto (fun t : ℝ => p - t • O) (𝓝[>] 0) (𝓝 p) := by
    simpa using ((show Continuous (fun t : ℝ => p-t • O) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hu : IsOpen (interior D.domain ∩ {z | 0 < z.1}) := isOpen_interior.inter
    (isOpen_lt continuous_const continuous_fst)
  obtain ⟨t,⟨ht₁,ht₂⟩,ht₀⟩ := ((ht.eventually
    (hu.mem_nhds (show p ∈ interior D.domain ∩ {z | 0 < z.1} from ⟨hp,hp'⟩))).and
    self_mem_nhdsWithin).exists
  change 0 < t at ht₀
  change 0 < (p-t • O).1 at ht₂
  obtain ⟨y,hy⟩ := ((start D.B).assigned_iff D.good ht₂.le).mp (interior_subset ht₁)
  change D.B.roof at y
  have hy' : (start D.B).assigned y D.q p := by
    intro i
    change D.B.marks y.val at i
    have hi : side ((D.B.tile y).coord D.q i) ((D.B.tile y).coord (p-t • O) i) := hy i
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      show O = _ from rfl,D.coeff_origin] at hi
    by_cases he : i = D.c y
    · subst i; rw [ite_eq_left rfl,mul_one] at hi
      exact ⟨ht₀.le.trans (sub_nonneg.mp hi.1),fun _ => D.up y⟩
    rw [ite_eq_right he,mul_zero,sub_zero] at hi
    exact hi
  have ey : y = x := (start D.B).assigned_unique hy' h
  subst y
  have hn : 0 ≤ (D.B.tile x).coord (p-t • O) (D.c x) := (hy (D.c x)).1
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show O = _ from rfl,D.coeff_origin,ite_eq_left rfl,mul_one] at hn
  exact ht₀.trans_le (sub_nonneg.mp hn)

end Cover
end AlgebraicLifting.StapledonAll
