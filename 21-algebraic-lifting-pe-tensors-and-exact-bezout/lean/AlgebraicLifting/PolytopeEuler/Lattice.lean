import AlgebraicLifting.PolytopeEuler.Coface

/-! Lower intervals, dimension and the rank-two intervals of the face lattice. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t a b : Finset E} {u v : Dual ℝ E} {x y : E}

theorem face_interval (ht : t ∈ faces s) : a ∈ faces t ↔ a ∈ faces s ∧ a ⊆ t := by
  constructor
  · intro ha
    refine ⟨?_,face_sub ha⟩
    rcases s.eq_empty_or_nonempty with rfl|hs
    · have h := Subset.antisymm (face_sub ht) (empty_subset _)
      rwa [h] at ha
    obtain ⟨x,hx⟩ := face_nonempty (face_nonempty hs ht) ha
    have hsub := face_sub ha
    have ht' := face_sub ht
    obtain ⟨u,hu⟩ := mem_faces.mp ht
    obtain ⟨v,hv⟩ := mem_faces.mp ha
    have h₁ := (winners_iff ht' (hsub hx)).mp hu
    have h₂ := (winners_iff hsub hx).mp hv
    have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ y : ↥(s \ t), u y + r * v y < u x + r * v x := by
      rw [eventually_all]
      intro y
      have g (z : E) : Continuous (fun r : ℝ => u z + r * v z) := by fun_prop
      exact (g y).continuousAt.eventually_lt (g x).continuousAt (by simpa using h₁.2 _ y.property)
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (he.filter_mono nhdsWithin_le_nhds)).exists
    refine mem_faces.mpr ⟨u + r • v,(winners_iff (Subset.trans hsub ht') hx).mpr ?_⟩
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    constructor
    · intro y hy
      rw [h₁.1 _ (hsub hy),h₂.1 _ hy]
    intro y hy
    obtain ⟨hys,hyn⟩ := mem_sdiff.mp hy
    by_cases hyt : y ∈ t
    · rw [h₁.1 y hyt]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (h₂.2 _ (mem_sdiff.mpr ⟨hyt,hyn⟩)) hr) _
    exact hr' ⟨y,mem_sdiff.mpr ⟨hys,hyt⟩⟩
  rintro ⟨ha,hsub⟩
  rcases s.eq_empty_or_nonempty with rfl|hs
  · have h := Subset.antisymm (face_sub ht) (empty_subset _)
    rwa [h]
  obtain ⟨x,hx⟩ := face_nonempty hs ha
  obtain ⟨u,hu⟩ := mem_faces.mp ha
  have he := (winners_iff (face_sub ha) hx).mp hu
  refine mem_faces.mpr ⟨u,(winners_iff hsub hx).mpr ⟨he.1,fun y hy => he.2 y ?_⟩⟩
  exact mem_sdiff.mpr ⟨face_sub ht (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩

theorem face_inter (ha : a ∈ faces s) (hb : b ∈ faces s) (hx : x ∈ a) (hy : x ∈ b) :
    a ∩ b ∈ faces s := by
  obtain ⟨u,rfl⟩ := mem_faces.mp ha
  obtain ⟨v,rfl⟩ := mem_faces.mp hb
  have h₁ := mem_winners.mp hx
  have h₂ := mem_winners.mp hy
  refine mem_faces.mpr ⟨u+v,?_⟩
  ext z
  simp only [mem_inter,mem_winners,LinearMap.add_apply]
  constructor
  · rintro ⟨h,h'⟩
    have hl := h₁.2 z h
    have hr := h₂.2 z h
    have hm := h' x h₁.1
    exact ⟨⟨h,fun p hp => by linarith only [hl,hr,hm,h₁.2 p hp]⟩,
      ⟨h,fun p hp => by linarith only [hl,hr,hm,h₂.2 p hp]⟩⟩
  exact fun h => ⟨h.1.1,fun _ hp => add_le_add (h.1.2 _ hp) (h.2.2 _ hp)⟩

def layer (s : Finset E) (k : ℕ) := (faces s).filter fun t => dim t = k

def between (s t : Finset E) (k : ℕ) := (layer s k).filter fun a => t ⊆ a

theorem mem_layer {k : ℕ} : a ∈ layer s k ↔ a ∈ faces s ∧ dim a = k := mem_filter
theorem mem_between {k : ℕ} : a ∈ between s t k ↔ a ∈ faces s ∧ dim a = k ∧ t ⊆ a := by
  simp only [between,mem_filter,mem_layer,and_assoc]

theorem dim_singleton (x : E) : dim ({x} : Finset E) = 0 := by
  rw [dim,coe_singleton,vectorSpan_singleton,finrank_bot]

theorem dim_card (hs : s.Nonempty) : dim s + 1 ≤ s.card := by
  let _ : Nonempty ↥s := ⟨⟨_,hs.choose_spec⟩⟩
  have h := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : ↥s → E)
  have e : Set.range (Subtype.val : ↥s → E) = (s : Set E) := by
    ext x
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hx => ⟨⟨_,hx⟩,rfl⟩⟩
  rw [e,Fintype.card_coe] at h
  exact h

variable [FiniteDimensional ℝ E]

theorem dim_mono (h : t ⊆ s) : dim t ≤ dim s :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

theorem dim_lt (hs : s.Nonempty) (ha : a ∈ faces s) (h : a ≠ s) : dim a < dim s :=
  dim_strict hs ha (Subset.refl _) ⟨face_sub ha,fun e => h (Subset.antisymm (face_sub ha) e)⟩

theorem face_eq (hs : s.Nonempty) (ha : a ∈ faces s) (hb : b ∈ faces s) (h : a ⊆ b)
    (hd : dim b ≤ dim a) : a = b := by
  by_contra he
  exact hd.not_gt (dim_strict hs ha (face_sub hb) ⟨h,fun e => he (Subset.antisymm h e)⟩)

/-- Every interval of rank two is a diamond, including the case of a
polygon vertex and the case of an edge of a three-dimensional polytope. -/
theorem diamond (hs : s.Nonempty) (ht : t ∈ faces s) (hd : dim s = dim t + 2) :
    (between s t (dim t + 1)).card = 2 := by
  have hne : t ≠ s := fun h => by rw [h] at hd; omega
  have he := coface_euler hs ht hne
  have hm : s ∈ cofaces s t := mem_cofaces.mpr ⟨self_face _,
    face_sub ht,fun h => hne (Subset.antisymm (face_sub ht) h)⟩
  have hb : (cofaces s t).erase s = between s t (dim t + 1) := by
    ext a
    rw [mem_erase,mem_cofaces,mem_between]
    constructor
    · rintro ⟨h,ha,h'⟩
      have := dim_strict hs ht (face_sub ha) h'
      have := dim_lt hs ha h
      exact ⟨ha,by omega,h'.1⟩
    rintro ⟨ha,ha',h⟩
    refine ⟨fun e => ?_,ha,h,fun h' => ?_⟩
    · rw [e] at ha'
      omega
    have he' := Subset.antisymm h h'
    rw [he'] at ha'
    omega
  rw [← sum_erase_add _ _ hm,hb] at he
  rw [sum_congr rfl (show ∀ a ∈ between s t (dim t + 1),
      (-1 : ℤ)^dim a = (-1 : ℤ)^(dim t + 1) from
        fun _ ha => by rw [(mem_between.mp ha).2.1]),sum_const,nsmul_eq_mul,hd,
        pow_succ,pow_succ,pow_succ] at he
  have hn : (-1 : ℤ)^dim t ≠ 0 := by positivity
  have h : ((between s t (dim t+1)).card : ℤ) = 2 := by
    apply mul_right_cancel₀ hn
    linarith
  exact_mod_cast h

theorem euler_by_rank (hs : s.Nonempty) :
    ∑ i ∈ range (dim s), (-1 : ℤ) ^ i * f s i = 1 - (-1 : ℤ) ^ dim s := by
  have h := sum_fiberwise_of_maps_to (s := (faces s).erase s) (t := range (dim s))
    (g := dim) (fun _ ha => mem_range.mpr (dim_lt hs (mem_erase.mp ha).2 (mem_erase.mp ha).1))
    (fun a => (-1 : ℤ) ^ dim a)
  rw [← euler_poincare hs,← h]
  refine sum_congr rfl fun i hi => ?_
  have he : ((faces s).erase s).filter (fun t => dim t = i) = layer s i := by
    ext t
    simp only [mem_filter,mem_erase,mem_layer]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => (mem_range.mp hi).ne (e ▸ h.2.symm),h.1⟩,h.2⟩⟩
  rw [he,sum_congr rfl (show ∀ a ∈ layer s i, (-1 : ℤ)^dim a = (-1 : ℤ)^i from
    fun _ ha => by rw [(mem_layer.mp ha).2]),sum_const,nsmul_eq_mul,mul_comm]
  rfl

end AlgebraicLifting.PolytopeEuler

