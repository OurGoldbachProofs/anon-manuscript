import AlgebraicLifting.Intersection.PickTheorem

/-! # Segments and points

The Bézout coefficients of the two coordinate differences recover
the integral parameter of any lattice point on the segment.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Set Edge

theorem embed_injective : Function.Injective embed := by
  intro p q h
  exact Prod.ext (Int.cast_injective (α := ℝ) (congrArg Prod.fst h))
    (Int.cast_injective (α := ℝ) (congrArg Prod.snd h))

theorem count_point (p : ℤ × ℤ) : count {embed p} = 1 := by
  have e : lattice {embed p} = {p} := Set.ext (fun _ => embed_injective.eq_iff)
  rw [count,e,ncard_singleton]

theorem step_parameter {a g : ℤ} (hg : 0 < g) (hd : g ∣ a) {j : ℤ} :
    (j : ℝ) * (↑(a/g) : ℝ) = (j : ℝ)/g * a := by
  have h : (↑(a/g) : ℝ) * g = a := by exact_mod_cast Int.ediv_mul_cancel hd
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hgr, mul_assoc, h]

theorem parameter_integral (a b : ℤ) {t : ℝ}
    (h₁ : ∃ u : ℤ, (u : ℝ) = t*a) (h₂ : ∃ v : ℤ, (v : ℝ) = t*b) :
    ∃ j : ℤ, (j : ℝ) = t * Int.gcd a b := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨u*Int.gcdA a b + v*Int.gcdB a b,?_⟩
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.gcd_eq_gcd_ab a b)
  push_cast at he ⊢
  rw [he,hu,hv]
  ring

theorem count_segment (p q : ℤ × ℤ) :
    count (segment ℝ (embed p) (embed q)) = Int.gcd (q.1-p.1) (q.2-p.2) + 1 := by
  let a := q.1-p.1
  let b := q.2-p.2
  let g : ℤ := Int.gcd a b
  by_cases hz : Int.gcd a b = 0
  · obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp hz
    have he : q = p := Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
    rw [he,segment_same,count_point]
    simp
  have hg : 0 < g := by dsimp [g]; exact_mod_cast Nat.pos_of_ne_zero hz
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  let f (j : ℤ) := (p.1+j*(a/g), p.2+j*(b/g))
  have he (j : ℤ) : embed (f j) = embed p + ((j : ℝ)/g) • (embed q - embed p) := by
    have h₁ := step_parameter hg (show g ∣ a from Int.gcd_dvd_left a b) (j := j)
    have h₂ := step_parameter hg (show g ∣ b from Int.gcd_dvd_right a b) (j := j)
    simp only [embed,f,Int.cast_add,Int.cast_mul,h₁,h₂,a,b,Int.cast_sub,
      Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk_sub_mk]
  have hec : ((Finset.Icc 0 g : Finset ℤ) : Set ℤ).ncard = Int.gcd a b + 1 := by
    rw [ncard_coe_finset, Int.card_Icc, sub_zero]
    omega
  rw [count, ← hec,lattice,segment_eq_image']
  symm
  apply Set.ncard_congr (fun j _ => f j)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨(j : ℝ)/g,⟨div_nonneg (Int.cast_nonneg h₁) hgr.le,
      (div_le_one hgr).mpr (Int.cast_le.mpr h₂)⟩,(he j).symm⟩
  · intro i j _ _ hij
    have h := congrArg embed hij
    rw [he,he,add_right_inj] at h
    have hd : embed q - embed p ≠ 0 := by
      intro e
      obtain rfl := embed_injective (sub_eq_zero.mp e)
      exact hz (by simp [a,b])
    exact Int.cast_injective (α := ℝ)
      ((div_left_inj₀ hgr.ne').mp (smul_left_injective ℝ hd h))
  · rintro z ⟨t,⟨ht₁,ht₂⟩,h⟩
    have h₁ : (p.1 : ℝ) + t*(q.1-p.1 : ℝ) = z.1 := congrArg Prod.fst h
    have h₂ : (p.2 : ℝ) + t*(q.2-p.2 : ℝ) = z.2 := congrArg Prod.snd h
    obtain ⟨j,hj⟩ := parameter_integral a b (t := t)
      ⟨z.1-p.1,by rw [Int.cast_sub]; dsimp [a]; rw [Int.cast_sub]; linarith⟩
      ⟨z.2-p.2,by rw [Int.cast_sub]; dsimp [b]; rw [Int.cast_sub]; linarith⟩
    have hje : (j : ℝ) = t * g := by simpa [g] using hj
    have hji : j ∈ Finset.Icc 0 g := by
      apply Finset.mem_Icc.mpr
      constructor
      · have hn : (0 : ℝ) ≤ j := hje.symm ▸ mul_nonneg ht₁ hgr.le
        exact_mod_cast hn
      · exact Int.cast_le (R := ℝ) |>.mp
          (hje.trans_le (mul_le_of_le_one_left hgr.le ht₂))
    refine ⟨j,hji,embed_injective ?_⟩
    rw [he,hje,mul_div_cancel_right₀ _ hgr.ne']
    exact h

theorem segment_empty_interior (p q : ℝ × ℝ) : interior (segment ℝ p q) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have h₁ : (x+r/2,y) ∈ segment ℝ p q := hball (by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero,abs_of_pos (half_pos hr)]
    exact max_lt (half_lt_self hr) hr)
  have h₂ : (x,y+r/2) ∈ segment ℝ p q := hball (by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero,abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr))
  have h₀ := interior_subset h
  rw [segment_eq_image'] at h₀ h₁ h₂
  obtain ⟨u,_,hu⟩ := h₀
  obtain ⟨v,_,hv⟩ := h₁
  obtain ⟨w,_,hw⟩ := h₂
  change (p.1+u*(q.1-p.1),p.2+u*(q.2-p.2)) = (x,y) at hu
  change (p.1+v*(q.1-p.1),p.2+v*(q.2-p.2)) = (x+r/2,y) at hv
  change (p.1+w*(q.1-p.1),p.2+w*(q.2-p.2)) = (x,y+r/2) at hw
  simp only [Prod.mk.injEq] at hu hv hw
  have hne : q.2-p.2 ≠ 0 := by
    intro he
    rw [he,mul_zero] at hu hw
    linarith [hu.2,hw.2]
  have he : u = v := mul_right_cancel₀ hne (add_left_cancel (hu.2.trans hv.2.symm))
  subst v
  linarith [hu.1,hv.1]

theorem perimeter_segment (P : Polygon) (p q : ℤ × ℤ)
    (he : P.body = segment ℝ (embed p) (embed q)) :
    P.perimeter = 2 * (Int.gcd (q.1-p.1) (q.2-p.2) : ℝ) := by
  have h := P.pick_closed
  rw [P.area_of_empty_interior (by rw [he, segment_empty_interior]),he,
    count_segment,Nat.cast_add,Nat.cast_one] at h
  linarith

theorem signedInside_segment (P : Polygon) (p q : ℤ × ℤ)
    (he : P.body = segment ℝ (embed p) (embed q)) :
    P.signedInside = 1 - (Int.gcd (q.1-p.1) (q.2-p.2) : ℝ) := by
  rw [P.signedInside_eq, P.area_of_empty_interior (by rw [he,segment_empty_interior]),
    he,count_segment,Nat.cast_add,Nat.cast_one]
  ring

end AlgebraicLifting.Intersection.Pick
