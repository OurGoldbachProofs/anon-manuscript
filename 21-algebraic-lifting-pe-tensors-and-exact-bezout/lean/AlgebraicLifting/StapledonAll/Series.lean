import AlgebraicLifting.StapledonAll.Cover

/-! The two disjoint partitions recover the closed and open Ehrhart series.
Subtracting the translate by the central lattice vector leaves one period. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

open HStar.Cap

namespace Cover
variable {d l : ℕ} {P : Set (Fin d → ℝ)} (D : Cover P l)

def scaled (t : ℕ) (z : Fin d → ℤ) : Space (Fin d) := (t,(l:ℝ) • embedZ z)

theorem scaled_cast {y : Grid (Fin d)} {t : ℕ} (ht : y.1 = t) :
    castGrid (expand l y) = scaled (l := l) t y.2 := by
  ext <;> simp [scaled,expand,castGrid,embedGrid,nsmul_eq_mul,ht]

theorem scale_iff (hl : 0 < l) {x : Fin d → ℝ} (t : ℕ) :
    (l:ℝ) • x ∈ (t:ℝ) • ((l:ℝ) • P) ↔ x ∈ (t:ℝ) • P := by
  rw [smul_comm]
  constructor
  · rintro ⟨z,hz,he⟩
    exact smul_right_injective (Fin d → ℝ) (by positivity : (l:ℝ) ≠ 0) he ▸ hz
  exact fun h => Set.smul_mem_smul_set h

theorem closed (t : ℕ) (z : Fin d → ℤ) :
    scaled (l := l) t z ∈ D.domain ↔ embedZ z ∈ (t:ℝ) • P := by
  rw [scaled,domain,cone_slice _ (Nat.cast_nonneg _) ⟨_,D.o,rfl⟩]
  change _ ∈ _ • HStarV7.poly D.w ↔ _
  rw [D.shape,scale_iff D.pos]

theorem opened (t : ℕ) (z : Fin d → ℤ) :
    scaled (l := l) t z ∈ interior D.domain ∧ 0 < (t:ℝ) ↔
      t ≠ 0 ∧ embedZ z ∈ (t:ℝ) • interior P := by
  by_cases ht : t = 0
  · simp [ht]
  have hp : 0 < (t:ℝ) := by positivity
  rw [and_iff_left hp,and_iff_right ht,scaled,domain,cone_open_slice _ hp]
  change _ ∈ _ • interior (HStarV7.poly D.w) ↔ _
  rw [D.shape,interior_smul₀ (Nat.cast_ne_zero.mpr D.pos.ne'),scale_iff D.pos]

theorem partition (R : ℝ → Prop) (t : ℕ) (U : Set (Fin d → ℤ))
    (h : ∀ z, z ∈ U ↔ ∃ x : D.B.roof, (start D.B).assigned x D.q (scaled (l := l) t z) ∧
      R ((D.B.tile x).coord (scaled (l := l) t z) (D.c x))) :
    Nat.card U = ∑ x : D.B.roof, Nat.card ((D.layer x).Slice R t) := by
  let S (x : D.B.roof) := (D.layer x).Slice R t
  let f : (Σ x, S x) → U := fun ⟨x,y⟩ =>
    ⟨y.val.val.2,(h _).mpr ⟨x,by
      rw [←scaled_cast y.val.property.1]
      exact ⟨y.val.property.2,y.property⟩⟩⟩
  rw [← Nat.card_sigma (β := S)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨x,y⟩ ⟨u,z⟩ he
    have hyz : y.val.val = z.val.val :=
      Prod.ext (y.val.property.1.trans z.val.property.1.symm) (congrArg Subtype.val he)
    have hx : (start D.B).assigned x D.q (castGrid (expand l y.val.val)) := y.val.property.2
    rw [hyz] at hx
    obtain rfl := (start D.B).assigned_unique (y := u) hx z.val.property.2
    rw [show y = z from Subtype.ext (Subtype.ext hyz)]
  rintro ⟨z,hz⟩
  obtain ⟨x,hx,hr⟩ := (h z).mp hz
  rw [←scaled_cast (y := ((t:ℤ),z)) rfl] at hx hr
  exact ⟨⟨x,⟨⟨(t,z),rfl,hx⟩,hr⟩⟩,rfl⟩

theorem closed_series : series P = ∑ x : D.B.roof, (D.layer x).total := by
  ext t
  rw [series,PowerSeries.coeff_mk,map_sum]
  have e : count P t = ∑ x : D.B.roof, Nat.card ((D.layer x).Slice (fun _ => True) t) := by
    apply D.partition _ _ {z | embedZ z ∈ (t:ℝ) • P}
    intro z
    rw [Set.mem_ofPred_eq,←D.closed,domain,(start D.B).assigned_iff D.good
      (show 0 ≤ (scaled (l := l) t z).1 from Nat.cast_nonneg _)]
    simp only [and_true]
    rfl
  rw [e,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [Layer.total,PowerSeries.coeff_mk]
  exact congrArg Nat.cast (Nat.card_congr
    (show (D.layer x).Slice (fun _ => True) t ≃ (D.layer x).Cell t from
      ⟨Subtype.val,fun y => ⟨y,trivial⟩,fun _ => rfl,fun _ => rfl⟩))

theorem open_series : openSeries (interior P) =
    ∑ x : D.B.roof, (D.layer x).rows (fun r => 0 < r) := by
  ext t
  rw [openSeries,PowerSeries.coeff_mk,map_sum]
  let U := {z : Fin d → ℤ | t ≠ 0 ∧ embedZ z ∈ (t:ℝ) • interior P}
  have h : Nat.card U = ∑ x : D.B.roof, Nat.card ((D.layer x).Slice (fun r => 0 < r) t) := by
    apply D.partition
    intro z
    rw [show U = _ from rfl,Set.mem_ofPred_eq,←D.opened]
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := ((start D.B).assigned_iff D.good
        (show 0 ≤ (scaled (l := l) t z).1 from Nat.cast_nonneg _)).mp (interior_subset hz.1)
      exact ⟨x,hx,(D.positive hx).mpr hz⟩
    rintro ⟨x,hx,hp⟩
    exact (D.positive hx).mp hp
  simp only [Layer.rows,PowerSeries.coeff_mk,← Nat.cast_sum,← h]
  by_cases ht : t = 0
  · simp [ht,U]
  simp [ht,U,count]
  rfl

theorem rows_closed : ∑ x : D.B.roof, (D.layer x).rows (fun r => r = 0) =
    series P - openSeries (interior P) := by
  rw [eq_sub_iff_add_eq,D.closed_series,D.open_series,←sum_add_distrib]
  exact sum_congr rfl fun x _ => ((D.layer x).separate _ _ (by intro r hr; rw [not_lt]; exact ⟨fun h => h.le,fun h => le_antisymm h hr⟩)).symm

theorem rows_period : ∑ x : D.B.roof, (D.layer x).rows (fun r => r < l) =
    (1-PowerSeries.X^l)*series P := by
  rw [sub_mul,one_mul,eq_sub_iff_add_eq,D.closed_series,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←D.period]
  exact ((D.layer x).separate _ _ (by simp)).symm

end Cover
end AlgebraicLifting.StapledonAll
