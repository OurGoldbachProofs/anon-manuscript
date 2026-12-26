import TwistCompatibility.Genus2.MumfordV6.Tests

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Elliptic.Odd
open scoped Classical
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ZMod p} {d x : ZMod p} {i j : Fin 5}

def others (i j : Fin 5) := (Finset.univ.erase j).erase i

theorem others_card (h : i ≠ j) : (others i j).card = 3 := by
  rw [others,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)]
  simp

theorem others_ne {l : Fin 5} (h : l ∈ others i j) : l ≠ i ∧ l ≠ j :=
  ⟨(Finset.mem_erase.mp h).1,(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1⟩

theorem branch_pair (hr : Function.Injective r) (hd : d ≠ 0) (hij : i ≠ j)
    (h : ∀ z, code r d z → z i = z j) :
    bit (d * ∏ l ∈ others i j, (r j-r l)) = 0 := by
  obtain ⟨z,hz,hb⟩ := branch r d j
  have he := hz.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩),h z hz,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add] at he
  have hn (l) (hl : l ∈ others i j) : r j-r l ≠ 0 := sub_ne_zero.mpr (hr.ne (others_ne hl).2.symm)
  rw [bit_mul hd (Finset.prod_ne_zero_iff.mpr hn),bit_prod _ _ hn]
  have hg := Finset.sum_congr (s₁ := others i j) (s₂ := others i j)
    (f := z) (g := fun l => bit d + bit (r j-r l)) rfl
    (fun l hl => (hb l (others_ne hl).2).trans (bit_mul hd (hn _ hl)))
  rw [Finset.sum_add_distrib,Finset.sum_const,others_card hij,show (3:ℕ) = 2+1 from rfl,
    add_smul,two_smul,CharTwo.add_self_eq_zero,zero_add,one_smul] at hg
  exact hg.symm.trans he

def ratio (r : Fin 5 → ZMod p) (i j l : Fin 5) := (r l-r i)/(r l-r j)

theorem ratio_point (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (hij : i ≠ j)
    (h : ∀ z, code r d z → z i = z j) :
    ∃ u : ZMod p, ¬IsSquare u ∧ ¬IsSquare ((u-1)*∏ l ∈ others i j, (u-ratio r i j l)) := by
  let S := others i j
  let a := ratio r i j
  have h₁ (l) (hl : l ∈ S) : r l-r i ≠ 0 := sub_ne_zero.mpr (hr.ne (others_ne hl).1)
  have h₂ (l) (hl : l ∈ S) : r l-r j ≠ 0 := sub_ne_zero.mpr (hr.ne (others_ne hl).2)
  have hi : Set.InjOn a (S : Set (Fin 5)) := by
    intro l hl m hm he
    have hk := (div_eq_div_iff (h₂ l hl) (h₂ m hm)).mp he
    apply hr
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hr.ne hij))
    linear_combination hk
  have hn : (1 : ZMod p) ∉ S.image a := by
    intro he
    obtain ⟨l,hl,ht⟩ := Finset.mem_image.mp he
    exact hij (hr (sub_right_inj.mp ((div_eq_one_iff_eq (h₂ l hl)).mp ht)))
  have hc : (insert 1 (S.image a)).card = 4 := by
    rw [Finset.card_insert_of_notMem hn,Finset.card_image_iff.mpr hi,show S.card = 3 from others_card hij]
  have hs (x) (hx : x ∈ insert 1 (S.image a)) : x ≠ 0 ∧ IsSquare x := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨one_ne_zero,IsSquare.one⟩
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,hb⟩ := branch r d l
    have he := h z hz
    rw [hb i (others_ne hl).1.symm,hb j (others_ne hl).2.symm,bit_mul hd (h₁ l hl),
      bit_mul hd (h₂ l hl)] at he
    refine ⟨div_ne_zero (h₁ l hl) (h₂ l hl),zero_bit.mp ?_⟩
    unfold a
    rw [ratio,bit_quot (h₁ l hl) (h₂ l hl),add_left_cancel he,
      CharTwo.add_self_eq_zero]
  obtain ⟨u,hu,ht⟩ := four_squares hp _ hc hs
  rw [Finset.prod_insert hn,Finset.prod_image hi] at ht
  exact ⟨u,hu,ht⟩

theorem pair (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (hij : i ≠ j) :
    ∃ z, code r d z ∧ z i ≠ z j := by
  by_contra! h
  obtain ⟨u,hu,hv⟩ := ratio_point hp hr hd hij h
  have ht := left_ne_zero_of_mul (nz_of_ns hv)
  let x := r j + (r j-r i)/(u-1)
  have h₁ : x-r j ≠ 0 := by
    unfold x
    rw [add_sub_cancel_left]
    exact div_ne_zero (sub_ne_zero.mpr (hr.ne hij.symm)) ht
  have h₂ : x-r i = u*(x-r j) := by unfold x; field_simp; ring
  let S := others i j
  have hl (l) (hl : l ∈ S) : (x-r l)*(u-1) = (r j-r l)*(u-ratio r i j l) := by
    have hn := sub_ne_zero.mpr (hr.ne (others_ne hl).2)
    unfold ratio x
    field_simp
    ring
  have hm : (∏ l ∈ S, (x-r l))*(u-1)^3 =
      (∏ l ∈ S, (r j-r l))*(∏ l ∈ S, (u-ratio r i j l)) := by
    have he := Finset.prod_congr rfl hl
    rw [Finset.prod_mul_distrib,Finset.prod_const,show S.card = 3 from others_card hij,
      Finset.prod_mul_distrib] at he
    exact he
  have hg : (d*∏ l, (x-r l))*(u-1)^4 =
      (d*∏ l ∈ S, (r j-r l))*u*((u-1)*∏ l ∈ S, (u-ratio r i j l))*(x-r j)^2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩),h₂]
    change (d*((x-r j)*(u*(x-r j)*∏ l ∈ S, (x-r l))))*(u-1)^4 = _
    linear_combination d*u*(u-1)*(x-r j)^2*hm
  have hq : d*∏ l ∈ S, (r j-r l) ≠ 0 := mul_ne_zero hd
    (Finset.prod_ne_zero_iff.mpr fun _ hl => sub_ne_zero.mpr (hr.ne (others_ne hl).2.symm))
  have hz := mul_ne_zero hq (nz_of_ns hu)
  have hv' := mul_ne_zero hz (nz_of_ns hv)
  have hb := mul_ne_zero hv' (pow_ne_zero 2 h₁)
  rw [← hg] at hb
  have hf := congrArg bit hg
  rw [bit_mul (left_ne_zero_of_mul hb) (pow_ne_zero _ ht),
    zero_bit.mpr (show IsSquare ((u-1)^4) by rw [show (4:ℕ) = 2*2 from rfl,pow_mul]; exact IsSquare.sq _),
    bit_mul hv' (pow_ne_zero _ h₁),bit_mul hz (nz_of_ns hv),bit_mul hq (nz_of_ns hu),
    branch_pair hr hd hij h,bit_one hu,bit_one hv,zero_bit.mpr (IsSquare.sq _),
    zero_add,CharTwo.add_self_eq_zero,add_zero,add_zero] at hf
  have hw := h _ (ordinary hd (zero_bit.mp hf) (left_ne_zero_of_mul hb))
  rw [h₂,bit_mul hd (mul_ne_zero (nz_of_ns hu) h₁),bit_mul hd h₁,
    bit_mul (nz_of_ns hu) h₁,bit_one hu] at hw
  exact one_ne_zero (add_right_cancel ((add_left_cancel hw).trans (zero_add _).symm))

end TwistCompatibility.Genus2.MumfordV6.Residue
