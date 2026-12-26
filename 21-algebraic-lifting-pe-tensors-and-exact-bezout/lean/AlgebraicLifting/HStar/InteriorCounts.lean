import AlgebraicLifting.HStar.EdgeGrowth

/-! Interior lattice sums in the second dilation and the penultimate coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Topology
variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem grid_finite (hc : IsCompact P) : (embedZ ⁻¹' P : Set (ι → ℤ)).Finite := by
  have he : IsClosedEmbedding (embedZ (ι := ι)) :=
    IsClosedEmbedding.piMap (fun _ : ι => Real.isClosedEmbedding_intCast)
  exact (he.isCompact_preimage hc).finite_of_discrete

omit [Fintype ι] in
theorem count_one (S : Set (ι → ℝ)) : count S 1 = Nat.card ↑(embedZ ⁻¹' S : Set (ι → ℤ)) := by
  rw [count,Nat.cast_one,one_smul]
  rfl

omit [Fintype ι] in
theorem all_lattice (hp : IntegralHull P) :
    convexHull ℝ (embedZ '' (embedZ ⁻¹' P)) = P := by
  obtain ⟨V,_,rfl⟩ := hp
  refine Set.Subset.antisymm (convexHull_min (Set.image_preimage_subset _ _)
    (convex_convexHull _ _)) (convexHull_mono ?_)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,subset_convexHull ℝ _ (Set.mem_image_of_mem _ hz),rfl⟩

theorem edge_grid {α : Type} [Fintype α] [LinearOrder α]
    (a : α → ι → ℤ) (D : Subdivision (embedZ ∘ a)) {E : Finset (α → ℝ)}
    (hE : Edges D E) :
    E.card ≤ count (interior (convexHull ℝ (Set.range (embedZ ∘ a)))) 2 := by
  let v := embedZ ∘ a
  let S := interior (convexHull ℝ (Set.range v))
  let T := {z : ι → ℤ // embedZ z ∈ (2 : ℝ) • S}
  have ht : Finite T := by
    have hc : IsCompact (convexHull ℝ (Set.range v)) :=
      (Set.finite_range _).isCompact_convexHull _
    exact Set.finite_coe_iff.mpr ((grid_finite (hc.smul (2 : ℝ))).subset
      (Set.preimage_mono (Set.smul_set_mono interior_subset)))
  have hu (w : E) : ∃ z : T, liftMap v w.val = (2,embedZ z.val) := by
    obtain ⟨i,j,hi,he⟩ := (hE _ w.property).2
    have hh : liftMap v w.val = (2,embedZ (a i + a j)) := by
      rw [he,map_add,lift_ray,lift_ray]
      ext <;> simp [v,embedGrid,one_add_one_eq_two]
    have hpos : 0 < w.val i := by
      rw [he,Pi.add_apply]
      exact add_pos_of_pos_of_nonneg (by simp [ray]) (ray_nn _ _)
    have hm := positive_lift (D.nonneg (hE _ w.property).1) hpos hi
    change liftMap v w.val ∈ interior (cone (liftMap v)) at hm
    rw [hh,cone_open_slice _ zero_lt_two] at hm
    exact ⟨⟨_,hm⟩,hh⟩
  choose f hf using hu
  have hinj : Function.Injective f := by
    intro w u he
    exact Subtype.ext (D.unique (hE _ w.property).1 (hE _ u.property).1
      (by change liftMap v _ = liftMap v _; rw [hf,hf,he]))
  rw [count,Nat.cast_ofNat]
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h

theorem interior_double (hp : IntegralHull P) (hd : 2 ≤ Fintype.card ι)
    (hi : 0 < count (interior P) 1) :
    count P 1 + (Fintype.card ι + 1) * count (interior P) 1 ≤
      count (interior P) 2 + (Fintype.card ι + 1) := by
  classical
  rw [count_one] at hi
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hi).1
  have hc : IsCompact P := by
    obtain ⟨V,hv,rfl⟩ := hp
    exact (hv.image _).isCompact_convexHull _
  let A := embedZ ⁻¹' P
  let _ : Fintype A := (grid_finite hc).fintype
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let a := fun z : A => z.val
  let v := embedZ ∘ a
  have hv : convexHull ℝ (Set.range v) = P :=
    (congrArg (convexHull ℝ) (Set.image_eq_range embedZ A).symm).trans (all_lattice hp)
  have hinj : Function.Injective v := by
    intro i j he
    exact Subtype.ext (funext fun k => Int.cast_injective (α := ℝ) (congrFun he k))
  let I := univ.filter (inside v)
  have hI (i : A) : i ∈ I ↔ inside v i := by simp [I]
  have hI' (i : A) : i ∈ I ↔ v i ∈ interior P := by rw [hI,inside,hv]
  have he : count (interior P) 1 = I.card := by
    let f : I → ↑(embedZ ⁻¹' interior P) := fun z => ⟨a z.val,(hI' _).mp z.property⟩
    rw [count_one,← Fintype.card_coe I,← Nat.card_eq_fintype_card]
    symm
    apply Nat.card_eq_of_bijective f
    refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↑(embedZ ⁻¹' interior P) => z.val) h)),?_⟩
    rintro ⟨z,hz⟩
    exact ⟨⟨⟨z,show embedZ z ∈ P from interior_subset hz⟩,(hI' _).mpr hz⟩,rfl⟩
  have ho : inside v ⟨x,show embedZ x ∈ P from interior_subset hx⟩ := by rw [inside,hv]; exact hx
  obtain ⟨D,E,hE,hle⟩ := interior_edges hd hinj ho hI
  have ht := edge_grid a D hE
  change E.card ≤ count (interior (convexHull ℝ (Set.range v))) 2 at ht
  rw [hv] at ht
  rw [he,count_one,Nat.card_eq_fintype_card]
  exact hle.trans (Nat.add_le_add_right ht _)

omit [Fintype ι] in
theorem penultimate {U : Set (ι → ℝ)} (h : Expansion P U) (hd : 1 ≤ dim P) :
    (hStar P).coeff (dim P - 1) =
      (count U 2 : ℝ) - (dim P + 1) * count U 1 := by
  have he := h.reflection 2 (by omega)
  rw [show dim P + 1 - 2 = dim P - 1 by omega] at he
  rw [← he,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp [openSeries,PowerSeries.coeff_one_pow,PowerSeries.coeff_one]
  ring

theorem hibi_ambient (hp : IntegralHull P) (hd : 2 ≤ Fintype.card ι)
    (hi : 0 < count (interior P) 1) :
    (hStar P).coeff 1 ≤ (hStar P).coeff (Fintype.card ι - 1) := by
  have hh := hi
  rw [count_one] at hh
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hh).1
  have hne : (interior P).Nonempty := ⟨embedZ x,hx⟩
  have hc : Convex ℝ P := by obtain ⟨_,_,rfl⟩ := hp; exact convex_convexHull _ _
  have he := full_dim hc hne
  have hle : (count P 1 : ℝ) + (Fintype.card ι + 1 : ℝ) * count (interior P) 1 ≤
      count (interior P) 2 + (Fintype.card ι + 1 : ℝ) := by
    exact_mod_cast interior_double hp hd hi
  rw [← he,coeff_one hp (hne.mono interior_subset),
    penultimate (ambient hp hne).1 (by omega),he]
  linarith

end AlgebraicLifting.HStar
