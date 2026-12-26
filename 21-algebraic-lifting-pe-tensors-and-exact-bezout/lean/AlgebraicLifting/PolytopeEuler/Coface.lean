import AlgebraicLifting.PolytopeEuler.Faces

/-! The link of an arbitrary face. Project the normal cones of the strict
cofaces along an exposing direction. Their cylinders partition precisely
the linear subspace of objectives constant on the given face. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t a b : Finset E} {u v : Dual ℝ E} {x y : E}

def cofaces (s t : Finset E) := (faces s).filter fun a => t ⊂ a

theorem mem_cofaces : a ∈ cofaces s t ↔ a ∈ faces s ∧ t ⊂ a := mem_filter

def cylinder (s a : Finset E) (u : Dual ℝ E) :=
  {v : Dual ℝ E | ∃ r : ℝ, winners s (v + r • u) = a}

def ratio (u : Dual ℝ E) (x y : E) : Dual ℝ (Dual ℝ E) :=
  (u x - u y)⁻¹ • (LinearMap.applyₗ y - LinearMap.applyₗ x)

theorem ratio_apply (u v : Dual ℝ E) (x y : E) :
    ratio u x y v = (v y - v x) / (u x - u y) := (div_eq_inv_mul _ _).symm

theorem ratio_iff (hu : winners s u = t) (hx : x ∈ t) (hy : y ∈ s \ t) (r : ℝ) :
    (v + r • u) y = (v + r • u) x ↔ ratio u x y v = r := by
  have h := sub_pos.mpr (((winners_iff (face_sub (mem_faces.mpr ⟨_,hu⟩)) hx).mp hu).2 y hy)
  rw [ratio_apply,div_eq_iff h.ne']
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  constructor <;> intro he <;> linarith

theorem cylinder_partition (hu : winners s u = t) (hx : x ∈ t) (ht : t ⊂ s)
    (hv : v ∈ flat t) : ∃! a, a ∈ cofaces s t ∧ v ∈ cylinder s a u := by
  obtain ⟨y,hy,hm⟩ := exists_max_image (s \ t) (fun z => ratio u x z v)
    (sdiff_nonempty.mpr ht.2)
  let r := ratio u x y v
  let w := v + r • u
  have h₀ := (winners_iff ht.1 hx).mp hu
  have he (z) (hz : z ∈ t) : w z = w x := by
    simp only [w,LinearMap.add_apply,LinearMap.smul_apply,(mem_flat hx).mp hv _ hz,h₀.1 _ hz]
  have hw : x ∈ winners s w := by
    refine mem_winners.mpr ⟨ht.1 hx,fun z hz => ?_⟩
    by_cases h : z ∈ t
    · exact (he _ h).le
    have h' := mem_sdiff.mpr ⟨hz,h⟩
    have hle : ratio u x z v ≤ r := hm z h'
    rw [ratio_apply,div_le_iff₀ (sub_pos.mpr (h₀.2 z h'))] at hle
    simp only [w,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith
  have win (z) (hz : z ∈ s) (hz' : w z = w x) : z ∈ winners s w :=
    mem_winners.mpr ⟨hz,fun _ h => ((mem_winners.mp hw).2 _ h).trans_eq hz'.symm⟩
  have hwy := win y (mem_sdiff.mp hy).1 ((ratio_iff hu hx hy r).mpr rfl)
  refine ⟨winners s w,⟨mem_cofaces.mpr ⟨mem_faces.mpr ⟨_,rfl⟩,
    fun _ h => win _ (ht.1 h) (he _ h),fun h => (mem_sdiff.mp hy).2 (h hwy)⟩,r,rfl⟩,?_⟩
  rintro a ⟨ha,r',hr'⟩
  obtain ⟨ha,hsub⟩ := mem_cofaces.mp ha
  obtain ⟨z,hz,hn⟩ := not_subset.mp hsub.2
  have hz' := mem_sdiff.mpr ⟨face_sub ha hz,hn⟩
  have hm' := (winners_iff (face_sub ha) (hsub.1 hx)).mp hr'
  have he' : r = r' := by
    apply le_antisymm
    · have hw' := (mem_winners.mp (show x ∈ winners s (v + r' • u) by rw [hr']; exact hsub.1 hx)).2
        y (mem_sdiff.mp hy).1
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hw'
      rw [show r = _ from ratio_apply u v x y,div_le_iff₀ (sub_pos.mpr (h₀.2 y hy))]
      linarith
    rw [← (ratio_iff hu hx hz' r').mp (hm'.1 z hz)]
    exact hm z hz'
  exact hr'.symm.trans (by rw [← he'])

theorem cylinder_cell (hs : s.Nonempty) (ha : a ∈ faces s) (u : Dual ℝ E) :
    Cell (cylinder s a u) (flat a ⊔ ℝ ∙ u) := by
  have hc := sector_cell hs ha
  constructor
  · rintro v ⟨r,hr⟩
    exact Submodule.mem_sup.mpr ⟨_,hc.subset hr,_,Submodule.mem_span_singleton.mpr
      ⟨-r,rfl⟩,by simp⟩
  · rintro v ⟨p,hp⟩ w ⟨q,hq⟩ b c hb hc' he
    refine ⟨b*p + c*q,?_⟩
    have h := hc.convex hp hq hb hc' he
    rw [add_smul,← smul_smul,← smul_smul,add_add_add_comm]
    simpa only [smul_add,sector,Set.mem_ofPred_eq] using h
  rintro v ⟨p,hp⟩ w hw
  obtain ⟨z,hz,z',hz',rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  filter_upwards [hc.move _ hp _ hz] with r hr
  refine ⟨p-r*q,?_⟩
  rw [smul_add,sub_smul p (r * q) u,← smul_smul,add_assoc,
    show r • z + r • q • u + (p • u - r • q • u) = p • u + r • z by abel,← add_assoc]
  exact hr

theorem cylinder_signs (hu : winners s u = t) (hx : x ∈ t) :
    ∃ L : Finset (Dual ℝ (Dual ℝ E)), ∀ v w : Dual ℝ E,
      (∀ g ∈ L, g v ≤ 0 ↔ g w ≤ 0) → ∀ a ∈ cofaces s t, v ∈ cylinder s a u → w ∈ cylinder s a u := by
  let pin (y : E) : Dual ℝ E →ₗ[ℝ] Dual ℝ E :=
    LinearMap.id + (ratio u x y).smulRight u
  let shift (p : E × E × E) : Dual ℝ (Dual ℝ E) :=
    ((LinearMap.applyₗ p.2.1 - LinearMap.applyₗ p.2.2) : Dual ℝ (Dual ℝ E)).comp (pin p.1)
  refine ⟨(s ×ˢ s ×ˢ s).image shift,?_⟩
  rintro v w h a ha ⟨r,hr⟩
  obtain ⟨ha,hsub⟩ := mem_cofaces.mp ha
  obtain ⟨y,hy,hn⟩ := not_subset.mp hsub.2
  have hy' := face_sub ha hy
  have he := (ratio_iff hu hx (mem_sdiff.mpr ⟨hy',hn⟩) r).mp
    (((winners_iff (face_sub ha) (hsub.1 hx)).mp hr).1 y hy)
  refine ⟨ratio u x y w,?_⟩
  have he' : pin y v = v + r • u := congrArg (fun t => v + t • u) he
  change winners s (pin y w) = a
  rw [← hr,← he']
  ext z
  simp only [mem_winners]
  refine and_congr_right fun hz => forall_congr' fun p => forall_congr' fun hp => ?_
  have hh := h _ (mem_image_of_mem shift (show (y,p,z) ∈ s ×ˢ s ×ˢ s from
    mem_product.mpr ⟨hy',mem_product.mpr ⟨hp,hz⟩⟩))
  exact (sub_nonpos.symm.trans (hh.trans sub_nonpos)).symm

theorem outside_flat (hu : winners s u = t) (hx : x ∈ t) (ha : a ∈ cofaces s t) :
    u ∉ flat a := by
  obtain ⟨ha,hsub⟩ := mem_cofaces.mp ha
  obtain ⟨y,hy,hn⟩ := not_subset.mp hsub.2
  have he := ((winners_iff (face_sub (mem_faces.mpr ⟨_,hu⟩)) hx).mp hu).2 y
    (mem_sdiff.mpr ⟨face_sub ha hy,hn⟩)
  exact fun h => he.ne ((mem_flat (hsub.1 hx)).mp h _ hy)

variable [FiniteDimensional ℝ E]

theorem coface_euler (hs : s.Nonempty) (ht : t ∈ faces s) (hne : t ≠ s) :
    ∑ a ∈ cofaces s t, (-1 : ℤ) ^ dim a = - (-1 : ℤ) ^ dim t := by
  obtain ⟨x,hx⟩ := face_nonempty hs ht
  obtain ⟨u,hu⟩ := mem_faces.mp ht
  obtain ⟨L,hL⟩ := cylinder_signs hu hx
  have hp : t ⊂ s := ⟨face_sub ht,fun he => hne (Subset.antisymm (face_sub ht) he)⟩
  have hd := dissection (cofaces s t) (fun a => cylinder s a u) (fun a ha =>
    ⟨_,cylinder_cell hs (mem_cofaces.mp ha).1 u⟩) (Cell.whole (flat t))
    (fun _ hv => cylinder_partition hu hx hp hv) L (fun _ _ _ _ hh => hL _ _ hh)
  rw [(Cell.whole _).weight_eq ⟨0,(flat t).zero_mem⟩] at hd
  have he (a) (ha : a ∈ cofaces s t) :
      (-1 : ℤ) ^ dim a = - (-1 : ℤ) ^ finrank ℝ E *
        weight ((flat t : Set (Dual ℝ E)) ∩ cylinder s a u) := by
    have hc := cylinder_cell hs (mem_cofaces.mp ha).1 u
    have hu' : u ∈ flat t := by rw [← hu]; exact winners_flat hs _
    have hsub : cylinder s a u ⊆ (flat t : Set (Dual ℝ E)) := by
      have hle : flat a ⊔ ℝ ∙ u ≤ flat t := sup_le
        (Submodule.dualAnnihilator_anti (vectorSpan_mono _ (mem_cofaces.mp ha).2.1))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hu')
      exact fun _ h => hle (hc.subset h)
    obtain ⟨v,hv⟩ := mem_faces.mp (mem_cofaces.mp ha).1
    have hn : (cylinder s a u).Nonempty := ⟨v,0,by simpa using hv⟩
    rw [Set.inter_eq_self_of_subset_right hsub,hc.weight_eq hn,
      Submodule.finrank_sup_span_singleton (outside_flat hu hx ha),← rank_flat a,
      pow_add,pow_succ,neg_mul,mul_assoc,← mul_assoc ((-1 : ℤ)^finrank ℝ (flat a)),← pow_add ((-1 : ℤ)) (finrank ℝ (flat a)),← two_mul,pow_mul]
    simp
  rw [sum_congr rfl he,← mul_sum,← hd,← rank_flat t,pow_add,neg_mul,mul_assoc,← pow_add,← two_mul,pow_mul]
  simp

theorem intervening (hs : s.Nonempty) (ht : t ∈ faces s) (hd : dim t + 1 < dim s) :
    ∃ a ∈ cofaces s t, a ≠ s := by
  obtain ⟨x,hx⟩ := face_nonempty hs ht
  obtain ⟨u,hu⟩ := mem_faces.mp ht
  have hne : t ≠ s := fun e => by rw [e] at hd; omega
  have hp : t ⊂ s := ⟨face_sub ht,fun he => hne (Subset.antisymm (face_sub ht) he)⟩
  by_contra! hn
  have hle : flat t ≤ flat s ⊔ ℝ ∙ u := by
    intro v hv
    obtain ⟨a,⟨ha,he⟩,_⟩ := cylinder_partition hu hx hp hv
    rw [hn _ ha] at he
    exact (cylinder_cell hs (self_face s) u).subset he
  have h := Submodule.finrank_mono hle
  rw [Submodule.finrank_sup_span_singleton (outside_flat hu hx (mem_cofaces.mpr ⟨self_face s,hp⟩))] at h
  have := rank_flat t
  have := rank_flat s
  omega

end AlgebraicLifting.PolytopeEuler

