import AlgebraicLifting.StapledonAll.Hollow

/-! Conversely both normal forms are hollow. A unit strip cannot
contain a unimodular image of the doubled triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll

open HStarV7 Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise


theorem prism_strip (p q : ℕ) :
    lawrence p q ⊆ {z : ℝ × ℝ | z.2 ∈ Set.Icc (0:ℝ) 1} := by
  apply convexHull_min
  · simp [Set.insert_subset_iff]
  exact (convex_Icc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

theorem prism_hollow (p q : ℕ) : inside (lawrence p q) = 0 := by
  have he : lattice (interior (lawrence p q)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x,y⟩ h
    have hy : (y:ℝ) ∈ interior (Set.Icc (0:ℝ) 1) := by
      apply interior_mono (s := Prod.snd '' lawrence p q)
      · exact Set.image_subset_iff.mpr (prism_strip p q)
      exact isOpenMap_snd.image_interior_subset _ (Set.mem_image_of_mem _ (show
        ((x:ℝ),(y:ℝ)) ∈ interior (lawrence p q) from h))
    rw [interior_Icc,Set.mem_Ioo] at hy
    have hh : (0:ℤ) < y ∧ y < 1 := by exact_mod_cast hy
    omega
  rw [inside,count,he,Set.ncard_empty]

theorem triangle_hollow : inside twoDelta.body = 0 := by
  have he : lattice (interior twoDelta.body) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x,y⟩ h
    change ((x:ℝ),(y:ℝ)) ∈ interior twoDelta.body at h
    have hx : (x:ℝ) ∈ interior (Set.Ici (0:ℝ)) := by
      apply interior_mono (s := Prod.fst '' twoDelta.body)
      · rintro _ ⟨⟨u,v⟩,hz,rfl⟩
        exact ((twoDelta_mem _ _).mp hz).1
      exact isOpenMap_fst.image_interior_subset _ (Set.mem_image_of_mem _ h)
    have hy : (y:ℝ) ∈ interior (Set.Icc 0 (2-(x:ℝ))) := by
      apply interior_mono (s := {t : ℝ | ((x:ℝ),t) ∈ twoDelta.body})
      · intro t ht
        obtain ⟨_,hl,hu⟩ := (twoDelta_mem _ _).mp ht
        exact ⟨hl,by linarith⟩
      exact mem_interior_iff_mem_nhds.mpr
        ((continuous_const.prodMk continuous_id').continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h))
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [interior_Icc,Set.mem_Ioo] at hy
    have h₁ : 0 < x := by exact_mod_cast hx
    have h₂ : 0 < y ∧ y < 2-x := by exact_mod_cast hy
    omega
  rw [inside,count,he,Set.ncard_empty]

theorem doubled_not_prism (p q : ℕ) : ¬ Unimodular twoDelta.body (lawrence p q) := by
  rintro ⟨A,hA⟩
  have bounded (z : ℝ × ℝ) (hz : z ∈ twoDelta.body) :
      (A.real z).2 ∈ Set.Icc (0:ℝ) 1 := prism_strip p q (hA ▸ Set.mem_image_of_mem A.real hz)
  let O := embed (0,0)
  have hO : O ∈ twoDelta.body := by simp [O,embed,twoDelta_mem]
  have locked (z : ℤ × ℤ) (hz : embed z + embed z ∈ twoDelta.body) :
      (A.real (embed z + embed z)).2 = (A.real O).2 := by
    have e₁ : A.real (embed z) = A.real.linear (embed z) + A.real O := by
      have h : A.real (embed z + O) = A.real.linear (embed z) + A.real O :=
        A.real.map_vadd _ _
      rw [show O = 0 by ext <;> simp [O,embed]] at h ⊢
      rw [add_zero] at h
      exact h
    have e₂ : A.real (embed z + embed z) = A.real.linear (embed z) + A.real (embed z) :=
      A.real.map_vadd _ _
    have h₀ := bounded O hO
    have h₂ := bounded _ hz
    have he : (A.real (embed z + embed z)).2 = 2*(A.real (embed z)).2-(A.real O).2 := by
      rw [e₂,e₁,Prod.snd_add,Prod.snd_add]
      ring
    rw [he] at h₂ ⊢
    simp only [O,A.agree,Set.mem_Icc] at h₀ h₂ ⊢
    simp only [embed] at h₀ h₂ ⊢
    generalize (A.integer (0,0)).2 = a at *
    generalize (A.integer z).2 = b at *
    have h₃ : 0 ≤ a ∧ a ≤ 1 := by exact_mod_cast h₀
    have h₄ : 0 ≤ 2*b-a ∧ 2*b-a ≤ 1 := by exact_mod_cast h₂
    exact_mod_cast (show 2*b-a = a by omega)
  let T := {w : ℝ × ℝ | w.2 = (A.real O).2}
  have ct : Convex ℝ T := (convex_singleton _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hs : twoDelta.body ⊆ A.real ⁻¹' T := by
    apply twoDelta_subset (S := A.real ⁻¹' T) (ct.affine_preimage A.real.toAffineMap)
    · change (A.real (0,0)).2 = (A.real O).2
      simp [O,embed]
    · have h : embed (1,0) + embed (1,0) = (2,0) := by ext <;> norm_num [embed]
      rw [←h]
      exact locked _ (by rw [h]; norm_num [twoDelta_mem])
    have h : embed (0,1) + embed (0,1) = (0,2) := by ext <;> norm_num [embed]
    rw [←h]
    exact locked _ (by rw [h]; norm_num [twoDelta_mem])
  have ht := Set.image_subset_iff.mpr hs
  rw [hA] at ht
  have zero : (0:ℝ) = (A.real O).2 := ht (show ((0:ℝ),0) ∈ lawrence p q from
    subset_convexHull _ _ (by simp))
  have one : (1:ℝ) = (A.real O).2 := ht (show ((0:ℝ),1) ∈ lawrence p q from
    subset_convexHull _ _ (by simp))
  exact zero_ne_one (zero.trans one.symm)

theorem hollow_polygon_iff (P : Polygon) (hf : (interior P.body).Nonempty) :
    inside P.body = 0 ↔ Unimodular P.body twoDelta.body ∨
      ∃ p q : ℕ, p ≤ q ∧ 1 ≤ q ∧ Unimodular P.body (lawrence p q) := by
  constructor
  · intro hi
    rcases hollow_polygon_classify P hf hi with h|⟨p,q,hpq,hq,hu,_⟩
    · exact Or.inl h.1
    exact Or.inr ⟨p,q,hpq,hq,hu⟩
  rintro (h|⟨p,q,_,_,h⟩)
  · exact h.counts.1.trans triangle_hollow
  exact h.counts.1.trans (prism_hollow p q)

end AlgebraicLifting.StapledonAll
