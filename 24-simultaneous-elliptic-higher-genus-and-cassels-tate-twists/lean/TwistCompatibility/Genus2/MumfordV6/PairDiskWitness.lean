import TwistCompatibility.Genus2.MumfordV6.PairDisk

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
open Elliptic.Mixed.Isogeny

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]}

private theorem disk_quot {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl (x/y) = cl x + cl y := by
  have ht := cl_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at ht
  rw [ht,add_assoc,twice,add_zero]

/-- Choose a nonsquare of the form 1+s² and take its reciprocal. Both
coordinates of the resulting decomposition of one are nonsquare units. -/
theorem nonsquare_complements (hp : p ≠ 2) :
    ∃ t : ℚ_[p], ‖t‖ = 1 ∧ 1-t ≠ 0 ∧ cl t = (0,1) ∧ cl (1-t) = (0,1) := by
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  obtain ⟨z,hz⟩ := nonsquare_translate ha (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let u : ℤ_[p] := z.val
  have he : PadicInt.toZMod u = z := by simp [u]
  have hu := nonzero_norm (unit_norm (x := u) (he ▸ hn))
  have ht : ¬ IsSquare (PadicInt.toZMod (1+u^2)) := by rw [map_add,map_pow,map_one,he]; exact hz
  have hv := nz_of_ns ht
  let b : ℚ_[p] := 1+(u : ℚ_[p])^2
  have hc : cl b = (0,1) := by
    unfold b
    rw [← PadicInt.coe_pow,← PadicInt.coe_one,← PadicInt.coe_add,cl_unit hv,bit_one ht]
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [← PadicInt.coe_pow,← PadicInt.coe_one,← PadicInt.coe_add]
    exact unit_norm hv
  have h0 := nonzero_norm hb
  have h₁ : 1-1/b = (u : ℚ_[p])^2/b := by
    field_simp
    simp [b]
  have h₂ := pow_ne_zero 2 hu
  exact ⟨1/b,by rw [norm_div,NormOneClass.norm_one,hb,div_one],
    h₁.symm ▸ div_ne_zero h₂ h0,
    by rw [disk_quot one_ne_zero h0,cl_square one_ne_zero IsSquare.one,zero_add,hc],
    by rw [h₁,disk_quot h₂ h0,cl_square h₂ (IsSquare.sq _),zero_add,hc]⟩

private theorem difference_in_disk {a c : Elliptic.Odd.Class}
    (h₁ : ![a,a+back r d,far r d 2,far r d 3,far r d 4] ∈ image r d)
    (h₂ : ![a+c,a+c+back r d,far r d 2,far r d 3,far r d 4] ∈ image r d) :
    ![c,c,0,0,0] ∈ image r d := by
  have h := (image r d).add_mem h₁ h₂
  convert h using 1
  ext i <;> fin_cases i <;> simp <;> grind

theorem pair_unit (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r 1‖ < ‖r 0-r j‖) :
    ∃ a : Elliptic.Odd.Class, a ≠ 0 ∧ (back r d = 0 → a.1 = 0) ∧
      ![a,a,0,0,0] ∈ image r d := by
  have hg := sub_ne_zero.mpr (hr.ne (by decide : (1 : Fin 5) ≠ 0))
  by_cases hn : cl (-1 : ℚ_[p]) + back r d = 0
  · have he := CharTwo.add_eq_zero.mp hn
    obtain ⟨t,ht,ht',hc,hc'⟩ := nonsquare_complements (p := p) hp
    let x := r 0+(r 1-r 0)*t
    have hx : x-r 0 = (r 1-r 0)*t := add_sub_cancel_left _ _
    have hy : x-r 1 = -(r 1-r 0)*(1-t) := by unfold x; ring
    refine ⟨(0,1),by decide,fun _ => rfl,difference_in_disk (pair_right hp hr hd h) ?_⟩
    apply Submodule.subset_span
    refine (rows_iff hp).mpr ⟨x,disk_factors hp ?_ _ _ ?_ ?_ ?_⟩
    · intro j hj
      rw [hx,norm_mul,ht,mul_one,norm_sub_rev]
      exact h j hj
    · rw [← add_assoc,twice,zero_add]
    · intro _
      rw [hx,cl_mul hg (nonzero_norm ht),hc,add_assoc]
    intro _
    rw [hy,cl_mul (neg_ne_zero.mpr hg) ht',cl_neg hg,hc',he]
    abel
  refine ⟨cl (-1 : ℚ_[p]) + back r d,hn,?_,difference_in_disk (pair_right hp hr hd h) ?_⟩
  · intro hz
    rw [hz,add_zero]
    exact parity_zero (by rw [norm_neg,NormOneClass.norm_one])
  apply Submodule.subset_span
  refine (rows_iff hp).mpr ⟨r 0,disk_factors hp ?_ _ _ ?_ (fun he => (he rfl).elim) ?_⟩
  · intro j hj
    rw [sub_self,norm_zero]
    exact (norm_nonneg _).trans_lt (h j hj)
  · rw [← add_assoc,twice,zero_add]
  intro _
  rw [← neg_sub (r 1) (r 0),cl_neg hg]
  ext <;> simp <;> grind

theorem pair_odd (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r 1‖ < ‖r 0-r j‖)
    (ha : back r d = 0) (j : Fin 5) (hj : 2 ≤ j.val)
    (hm : ∀ i : Fin 5, 2 ≤ i.val → ‖r 0-r j‖ ≤ ‖r 0-r i‖) :
    ∃ b : Elliptic.Odd.Class, b.1 = 1 + (far r d j).1 ∧
      ![b,b,far r d 2,far r d 3,far r d 4] ∈ image r d := by
  have hg := sub_ne_zero.mpr (hr.ne (by decide : (1 : Fin 5) ≠ 0))
  have hl : ‖r 1-r 0‖ < ‖r 0-r j‖ := by rw [norm_sub_rev]; exact h j hj
  have hn := norm_pos_iff.mp ((norm_nonneg _).trans_lt hl)
  let q := (r 1-r 0)/(r 0-r j)
  have he : ‖q‖ < 1 := by
    rw [show q = (r 1-r 0)/(r 0-r j) from rfl,norm_div,div_lt_one (norm_pos_iff.mpr hn)]
    exact hl
  by_cases hv : (cl q).1 = 0
  · let u := (p : ℚ_[p]) * (r 0-r j)
    have hu : ‖u‖ < ‖r 0-r j‖ := by
      unfold u
      rw [norm_mul]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) Padic.norm_p_lt_one
    have hw := depth_gap (div_ne_zero hg hn) he hv
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn),← norm_mul] at hw
    refine ⟨cl d+cl u,?_,Submodule.subset_span ((rows_iff hp).mpr ⟨r 0+u,
      disk_factors hp ?_ _ _ ?_ ?_ ?_⟩)⟩
    · rw [far,show u = (p : ℚ_[p]) * (r 0-r j) from rfl,cl_mul prime_ne hn,cl_prime,Prod.fst_add,Prod.fst_add,
        Prod.fst_add]
      abel
    · intro i hi
      rw [add_sub_cancel_left]
      exact hu.trans_le (hm i hi)
    · rw [twice,ha]
    · intro _
      rw [add_sub_cancel_left]
    intro _
    rw [show r 0+u-r 1 = u-(r 1-r 0) by ring,dominates hp hw]
  have ht := odd_bit hv
  unfold q at ht
  rw [disk_quot hg hn,Prod.fst_add] at ht
  have hr' := pair_right hp hr hd h
  simp only [ha,add_zero] at hr'
  refine ⟨_,?_,hr'⟩
  rw [far,Prod.fst_add,Prod.fst_add]
  grind

end TwistCompatibility.Genus2.MumfordV6.Tree
