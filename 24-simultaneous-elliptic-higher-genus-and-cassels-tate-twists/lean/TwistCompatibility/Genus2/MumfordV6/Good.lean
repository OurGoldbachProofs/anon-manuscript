import TwistCompatibility.Genus2.MumfordV6.Full

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Elliptic.Odd PadicGeneral PadicGeneral.Mumford Module
open scoped Classical
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℤ_[p]} {d : ℚ_[p]}

def roots (r : Fin 5 → ℤ_[p]) : Fin 5 → ℚ_[p] := fun i => r i

def reduce (r : Fin 5 → ℤ_[p]) : Fin 5 → ZMod p := fun i => PadicInt.toZMod (r i)

theorem injective (hr : Function.Injective (reduce r)) : Function.Injective (roots r) :=
  fun _ _ he => hr (congrArg PadicInt.toZMod (Subtype.ext he))

theorem chosen (hr : Function.Injective (reduce r)) (x : ZMod p) :
    ∃ a : ℤ_[p], PadicInt.toZMod a = x ∧
      ∀ i, (a : ℚ_[p]) ≠ roots r i → x ≠ reduce r i := by
  by_cases h : ∃ i, x = reduce r i
  · obtain ⟨i,rfl⟩ := h
    exact ⟨r i,rfl,fun j hn he => hn (congrArg (roots r) (hr he))⟩
  push Not at h
  exact ⟨x.val,by simp,fun i _ => h i⟩

theorem lift (hp : p ≠ 2) (hr : Function.Injective (reduce r)) (hd : d ≠ 0)
    (hv : (cl d).1 = 0) (z : Fin 5 → F) (hz : code (reduce r) (PadicInt.toZMod (angular d)) z) :
    (fun i => ((0:F),z i)) ∈ image (roots r) d := by
  obtain ⟨ht,x,hx⟩ := hz
  obtain ⟨a,ha,hn⟩ := chosen hr x
  apply Submodule.subset_span
  rw [rows_iff hp]
  refine ⟨a,?_,?_⟩
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Prod.mk_add_mk] at ht ⊢
    rw [ht]; rfl
  intro i hi
  have hu := hn i hi
  have he : PadicInt.toZMod (a-r i) ≠ 0 := by rw [map_sub,ha]; exact sub_ne_zero.mpr hu
  have hc : cl d = (0,bit (PadicInt.toZMod (angular d))) := Prod.ext hv rfl
  change ((0:F),z i) = cl d + cl ((a : ℚ_[p]) - (r i : ℚ_[p]))
  rw [← PadicInt.coe_sub,cl_unit he,map_sub,ha,hc,hx i hu,bit_mul (angular_nonzero hd)
    (sub_ne_zero.mpr hu),Prod.mk_add_mk,zero_add]
  rfl

def units : Five →ₗ[F] (Fin 4 → F) where
  toFun x i := (x i.castSucc).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem good_lower (hp : p ≠ 2) (hr : Function.Injective (reduce r)) (hd : d ≠ 0) :
    4 ≤ finrank F (image (roots r) d) := by
  by_cases hv : (cl d).1 = 0
  · have h := full hp hr (angular_nonzero hd) ((image (roots r) d).map units)
      (fun z hz => ⟨_,lift hp hr hd hv z hz,rfl⟩)
    have hh := Submodule.finrank_map_le units (image (roots r) d)
    rw [h,finrank_top] at hh
    simpa using hh
  have hz : depths (roots r) = 0 := by
    funext i j
    by_cases he : i = j
    · rw [depths,he,sub_self,cl_zero]
      rfl
    have hn : PadicInt.toZMod (r i-r j) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr (hr.ne he)
    exact parity_zero (by rw [roots,roots,← PadicInt.coe_sub]; exact unit_norm hn)
  have ht : transfer (cl d).1 (depths (roots r)) * 1 = 1 := by
    rw [mul_one,hz,odd_bit hv]
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact (graph_dimension hp (injective hr) hd ht).ge.trans
    (Submodule.finrank_map_le project (image (roots r) d))

theorem good (hp : p ≠ 2) (hr : Function.Injective (reduce r)) (hd : d ≠ 0) :
    finrank F (image (roots r) d) = 4 ∧ divisorSpan (roots r) d = image (roots r) d := by
  have hh := image_le (injective hr) hd
  have hl := good_lower hp hr hd
  have hu := rank_at_most_four hp (injective hr) hd
  have hm := Submodule.finrank_mono hh
  exact ⟨le_antisymm (hm.trans hu) hl,
    (Submodule.eq_of_le_of_finrank_eq hh (le_antisymm hm (hu.trans hl))).symm⟩

theorem affine (hp : p ≠ 2) (hr : Function.Injective (reduce r)) (hd : d ≠ 0)
    (a : ℚ_[p]) {b : ℚ_[p]} (hb : b ≠ 0) :
    let s := fun i => a+b*roots r i
    finrank F (image s d) = 4 ∧ divisorSpan s d = image s d := by
  intro s
  have hs : Function.Injective s := fun _ _ he =>
    injective hr (mul_left_cancel₀ hb (add_left_cancel he))
  have hi : image (roots r) (d*b) ≤ image s d := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,hx⟩ := (rows_iff hp).mp hz
    apply Submodule.subset_span
    rw [rows_iff hp]
    refine ⟨a+b*x,hx.1,?_⟩
    intro i h
    have hn : x ≠ roots r i := fun he => h (by rw [he])
    rw [hx.2 i hn,show a+b*x-s i = b*(x-roots r i) by unfold s; ring,cl_mul hd hb,
      cl_mul hb (sub_ne_zero.mpr hn),add_assoc]
  have hh := image_le hs hd
  have hl := (good_lower hp hr (mul_ne_zero hd hb)).trans (Submodule.finrank_mono hi)
  have hu := rank_at_most_four hp hs hd
  have hm := Submodule.finrank_mono hh
  exact ⟨le_antisymm (hm.trans hu) hl,
    (Submodule.eq_of_le_of_finrank_eq hh (le_antisymm hm (hu.trans hl))).symm⟩

/-- Good reduction after an affine change of variable, at arbitrary
common root depth and for every twist. -/
theorem equal_depth (hp : p ≠ 2) {s : Fin 5 → ℚ_[p]} (hd : d ≠ 0)
    {b : ℚ_[p]} (hb : b ≠ 0) (hs : ∀ i j, i ≠ j → ‖s i-s j‖ = ‖b‖) :
    finrank F (image s d) = 4 ∧ divisorSpan s d = image s d := by
  let a := s 0
  have h₀ : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have h₁ (i : Fin 5) : ‖(s i-a)/b‖ ≤ 1 := by
    by_cases hi : i = 0
    · simp [hi,a]
    rw [norm_div,hs i 0 hi,div_self h₀]
  let t : Fin 5 → ℤ_[p] := fun i => ⟨_,h₁ i⟩
  have hr : Function.Injective (reduce t) := by
    intro i j he
    by_contra hn
    have ht : ‖((t i-t j : ℤ_[p]) : ℚ_[p])‖ = 1 := by
      rw [PadicInt.coe_sub]
      change ‖(s i-a)/b-(s j-a)/b‖ = 1
      rw [← sub_div,sub_sub_sub_cancel_right,norm_div,hs i j hn,div_self h₀]
    exact residue_ne ht (by rw [map_sub]; exact sub_eq_zero.mpr he)
  have he : (fun i => a+b*roots t i) = s := by
    funext i
    change a+b*((s i-a)/b) = s i
    rw [mul_div_cancel₀ _ hb,add_sub_cancel]
  have hw := affine hp hr hd a hb
  change finrank F (image (fun i => a+b*roots t i) d) = 4 ∧
    divisorSpan (fun i => a+b*roots t i) d = image (fun i => a+b*roots t i) d at hw
  rwa [he] at hw

end TwistCompatibility.Genus2.MumfordV6.Residue
