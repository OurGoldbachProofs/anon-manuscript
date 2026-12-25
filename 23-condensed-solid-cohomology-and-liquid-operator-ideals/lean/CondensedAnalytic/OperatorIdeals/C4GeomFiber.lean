import CondensedAnalytic.OperatorIdeals.C4GeomWitt

/-! The nonzero null cone outside a maximal subspace splits into sets
of size p³ − p², each the difference of two linear spaces. -/
noncomputable section
open Finset Module Submodule
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
open CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {U : Submodule (ZMod p) E}

def blade (U : Submodule (ZMod p) E) (x : E) := U ⊔ (ZMod p) ∙ x
def bladeNull (U : Submodule (ZMod p) E) (B : LinearMap.BilinForm (ZMod p) E) (x : E) :=
  blade (base U B x) x

lemma blade_mem {x y : E} :
    y ∈ blade U x ↔ ∃ z ∈ U, ∃ c : ZMod p, y = z + c • x := by
  constructor
  · intro hy
    obtain ⟨v,hv,w,hw,he⟩ := mem_sup.mp hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    exact ⟨v,hv,c,he.symm⟩
  rintro ⟨v,hv,c,rfl⟩
  exact mem_sup.mpr ⟨v,hv,c • x,mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩

lemma off_axis {x y : E} {d : ZMod p} (hy : y ∈ U) (hd : d ≠ 0) (hx : x ∉ U) :
    y + d • x ∉ U := by
  intro h
  have hh := U.smul_mem d⁻¹ (U.sub_mem h hy)
  rw [add_sub_cancel_left,inv_smul_smul₀ hd] at hh
  exact hx hh

lemma blade_pair {x z : E} (hs : B.IsSymm) (hu : NullSpace B U)
    (hx : B x x = 0) (hz : z ∈ U) (c : ZMod p) :
    B (z+c • x) (z+c • x) = 2*c*B x z := by
  simp only [map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
    hu _ hz _ hz,hx,hs.eq z x]
  ring

variable [Fintype E]

lemma same_blade {x z : E} (hx : x ∉ U) (hz : z ∈ U) {c : ZMod p} (hc : c ≠ 0) :
    blade U (z + c • x) = blade U x := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact blade_mem.mpr ⟨z,hz,c,rfl⟩
  rw [blade,blade,rank_extend hx,rank_extend (off_axis hz hc hx)]

lemma blade_dim {x : E} (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (hr : finrank (ZMod p) U = 3)
    (hu : NullSpace B U) (hx : x ∉ U) (hx' : B x x = 0) :
    finrank (ZMod p) (base U B x) = 2 ∧ finrank (ZMod p) (bladeNull U B x) = 3 := by
  have hd' := base_rank hr (transverse hs hb hd hr hu hx hx')
  have hh : x ∉ base U B x := fun h => hx (base_mem.mp h).1
  exact ⟨hd',by rw [bladeNull,blade,rank_extend hh,hd']⟩

def points (U : Submodule (ZMod p) E) := (U : Set E).toFinset

lemma points_mem {x : E} : x ∈ points U ↔ x ∈ U := by simp [points]

lemma points_card {d : ℕ} (hd : finrank (ZMod p) U = d) : (points U).card = p^d := by
  rw [points,Set.toFinset_card]
  change Fintype.card U = _
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,hd]

lemma base_subset (U : Submodule (ZMod p) E) (B : LinearMap.BilinForm (ZMod p) E) (x : E) :
    points (base U B x) ⊆ points (bladeNull U B x) :=
  fun _ hi => points_mem.mpr (mem_sup_left (points_mem.mp hi))

variable [DecidableEq E]
def outside (U : Submodule (ZMod p) E) (B : LinearMap.BilinForm (ZMod p) E) :=
  (cone B).filter (fun x => x ∉ U)

theorem fiber_eq {x : E} (hp : 3 ≤ p) (hs : B.IsSymm) (hu : NullSpace B U)
    (hx : x ∉ U) (hx' : B x x = 0) :
    ((outside U B).filter fun y => blade U y = blade U x) =
      points (bladeNull U B x) \ points (base U B x) := by
  ext y
  rw [mem_filter,outside,mem_filter,mem_cone,mem_sdiff,points_mem,points_mem]
  constructor
  · rintro ⟨⟨⟨_,hy⟩,hy'⟩,he⟩
    have hm : y ∈ blade U x := he ▸ (show y ∈ blade U y from
      mem_sup_right (mem_span_singleton_self _))
    obtain ⟨z,hz,c,rfl⟩ := blade_mem.mp hm
    have hc : c ≠ 0 := by rintro rfl; simp [hz] at hy'
    have h₂ : (2:ZMod p) ≠ 0 := by
      have hh := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
      simpa using hh
    rw [blade_pair hs hu hx' hz] at hy
    have hzero := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h₂ hc)
    exact ⟨blade_mem.mpr ⟨z,base_mem.mpr ⟨hz,hzero⟩,c,rfl⟩,fun hk => hy' (base_mem.mp hk).1⟩
  rintro ⟨hy,hy'⟩
  obtain ⟨z,hz,c,rfl⟩ := blade_mem.mp hy
  have hc : c ≠ 0 := by rintro rfl; simp [hz] at hy'
  obtain ⟨hz₁,hz₂⟩ := base_mem.mp hz
  have he := off_axis hz₁ hc hx
  exact ⟨⟨⟨fun h => he (h.symm ▸ U.zero_mem),by rw [blade_pair hs hu hx' hz₁,hz₂,mul_zero]⟩,
    he⟩,same_blade hx hz₁ hc⟩

theorem fiber_spaces {P : Submodule (ZMod p) E}
    (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (hr : finrank (ZMod p) U = 3) (hu : NullSpace B U)
    (hP : P ∈ (outside U B).image (blade U)) :
    ∃ V W : Submodule (ZMod p) E, finrank (ZMod p) V = 3 ∧ finrank (ZMod p) W = 2 ∧
      points W ⊆ points V ∧ ((outside U B).filter fun y => blade U y = P) =
        points V \ points W := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
  obtain ⟨hx',hx⟩ := mem_filter.mp hx
  have he := ((mem_cone _).mp hx').2
  obtain ⟨hw,hv⟩ := blade_dim hs hb hd hr hu hx he
  exact ⟨_,_,hv,hw,base_subset U B x,fiber_eq hp hs hu hx he⟩

theorem blade_count (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (hr : finrank (ZMod p) U = 3) (hu : NullSpace B U) :
    ((outside U B).image (blade U)).card ≤ 2*p^3 := by
  let I := outside U B
  let J := I.image (blade U)
  have hc (P) (hP : P ∈ J) :
      (I.filter fun y => blade U y = P).card = p^3-p^2 := by
    obtain ⟨V,W,hv,hw,hsub,he⟩ := fiber_spaces hp hs hb hd hr hu hP
    rw [show I = _ from rfl,he,card_sdiff_of_subset hsub,points_card hv,points_card hw]
  have hsum : J.card * (p^3-p^2) ≤ p^6 := by
    have hm (x : E) (hx : x ∈ I) : blade U x ∈ J := mem_image_of_mem _ hx
    have ht := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at ht
    rw [sum_congr rfl hc,sum_const,smul_eq_mul] at ht
    exact ht.trans_le ((card_filter_le _ _).trans (by
      rw [card_cone,odd_zeros (m := 3) hp hs hb hd]; exact Nat.sub_le _ _))
  have he : p^3 ≤ 2*(p^3-p^2) := by
    have ht : 2*p^2 ≤ p^3 := by rw [pow_succ p 2,mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) 3)
  change J.card * _ ≤ _
  calc
    _ ≤ J.card * (2*(p^3-p^2)) := Nat.mul_le_mul_left _ he
    _ = 2*(J.card*(p^3-p^2)) := by ring
    _ ≤ 2*p^6 := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

end CondensedAnalytic.OperatorIdeals.Further
