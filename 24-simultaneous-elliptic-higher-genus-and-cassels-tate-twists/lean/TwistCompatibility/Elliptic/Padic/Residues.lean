import TwistCompatibility.Elliptic.Padic.Secant

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

theorem bit_one {x : ZMod p} (h : ¬ IsSquare x) : bit x = 1 := by rw [bit,ite_eq_right h]

theorem nz_of_ns {x : ZMod p} (h : ¬ IsSquare x) : x ≠ 0 := by
  rintro rfl
  exact h IsSquare.zero

/-- A fractional linear map avoiding 1 cannot send every nonsquare to a square.
Multiplication by a fixed nonsquare would give a nonsurjective injection. -/
theorem nonsquare_pair (hp : p ≠ 2) {h k : ZMod p} (hh : IsSquare h)
    (hk : IsSquare k) (hd : h ≠ k) :
    ∃ x : ZMod p, ¬IsSquare x ∧ ¬IsSquare ((x-h)*(x-k)) := by
  by_contra! H
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  have u0 := nz_of_ns hu
  let T := {x : ZMod p // ¬IsSquare x}
  have ne (x : T) : x.val-k ≠ 0 := sub_ne_zero.mpr (fun e => x.property (e ▸ hk))
  have ns (x : T) : ¬ IsSquare (u * ((x.val-h)/(x.val-k))) := by
    have h0 : x.val-h ≠ 0 := sub_ne_zero.mpr (fun e => x.property (e ▸ hh))
    have ht : IsSquare ((x.val-h)/(x.val-k)) := by
      rw [show (x.val-h)/(x.val-k) = ((x.val-h)*(x.val-k))/((x.val-k)^2) by
        field_simp [ne x]]
      exact (H x.val x.property).div (IsSquare.sq _)
    intro he
    have hb := bit_mul u0 (div_ne_zero h0 (ne x))
    rw [bit_one hu,bit,ite_eq_left he,bit,ite_eq_left ht,add_zero] at hb
    exact zero_ne_one hb
  let f : T → T := fun x => ⟨_,ns x⟩
  have inj : Function.Injective f := by
    intro x y he
    have ht := mul_left_cancel₀ u0 (congrArg Subtype.val he :
      u * ((x.val-h)/(x.val-k)) = u * ((y.val-h)/(y.val-k)))
    have hr := (div_eq_div_iff (ne x) (ne y)).mp ht
    apply Subtype.ext
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination hr
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective inj) ⟨u,hu⟩
  have he : u * ((x.val-h)/(x.val-k)) = u := congrArg Subtype.val hx
  have hr := (div_eq_one_iff_eq (ne x)).mp (mul_left_cancel₀ u0 (he.trans (mul_one u).symm))
  exact hd (sub_right_inj.mp hr)

theorem residue_ne {a : ℤ_[p]} (h : ‖(a : ℚ_[p])‖ = 1) : PadicInt.toZMod a ≠ 0 := by
  rw [Ne,Mixed.Isogeny.small_iff,PadicInt.norm_def,h]
  exact lt_irrefl _

theorem projection_residue (hp : p ≠ 2) (h k : ℤ_[p])
    (hd : PadicInt.toZMod h ≠ PadicInt.toZMod k) :
    ∃ b c, Hit (h : ℚ_[p]) k (0,1) b c := by
  by_cases hh : IsSquare (PadicInt.toZMod h)
  · by_cases hk : IsSquare (PadicInt.toZMod k)
    · obtain ⟨t,ht,hn⟩ := nonsquare_pair hp hh hk hd
      let x : ℤ_[p] := t.val
      have hx : PadicInt.toZMod x = t := by simp [x]
      have hx0 : PadicInt.toZMod x ≠ 0 := hx ▸ nz_of_ns ht
      have hh' : PadicInt.toZMod (x-h) ≠ 0 := by
        rw [map_sub,hx]
        exact left_ne_zero_of_mul (nz_of_ns hn)
      have hk' : PadicInt.toZMod (x-k) ≠ 0 := by
        rw [map_sub,hx]
        exact right_ne_zero_of_mul (nz_of_ns hn)
      refine ⟨cl ((x : ℚ_[p])-(h : ℚ_[p])),cl ((x : ℚ_[p])-(k : ℚ_[p])),Or.inr ⟨x,?_,?_,fun _ => rfl,fun _ => rfl⟩⟩
      · rw [← PadicInt.coe_sub,← PadicInt.coe_sub,cl_unit hh',cl_unit hk',add_assoc,
          Prod.mk_add_mk,Prod.mk_add_mk,← bit_mul hh' hk',map_sub,map_sub,hx,bit_one hn]
        decide +kernel
      · intro _
        rw [cl_unit hx0,hx,bit_one ht]
    · have ha := root_right (h : ℚ_[p]) (k : ℚ_[p])
      rw [cl_unit (nz_of_ns hk),bit_one hk] at ha
      exact ⟨_,_,ha⟩
  · have ha := root_left (h : ℚ_[p]) (k : ℚ_[p])
    rw [cl_unit (nz_of_ns hh),bit_one hh] at ha
    exact ⟨_,_,ha⟩

theorem projection (hp : p ≠ 2) {h k : ℚ_[p]} (hh : ‖h‖ ≤ 1) (hk : ‖k‖ ≤ 1)
    (hd : ‖h-k‖ = 1) : ∃ b c, Hit h k (0,1) b c := by
  let a : ℤ_[p] := ⟨h,hh⟩
  let b : ℤ_[p] := ⟨k,hk⟩
  apply projection_residue hp a b
  rw [← sub_ne_zero,← map_sub]
  exact residue_ne (a := a-b) hd

end TwistCompatibility.Elliptic.Odd
