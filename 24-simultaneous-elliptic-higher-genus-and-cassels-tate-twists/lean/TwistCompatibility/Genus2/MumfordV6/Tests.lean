import TwistCompatibility.Genus2.MumfordV6.Coset

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Elliptic.Odd
open scoped Classical
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ZMod p} {d x : ZMod p} {i j : Fin 5}

def code (r : Fin 5 → ZMod p) (d : ZMod p) (z : Fin 5 → F) : Prop :=
  ∑ i, z i = 0 ∧ ∃ x, ∀ i, x ≠ r i → z i = bit (d*(x-r i))

theorem branch (r : Fin 5 → ZMod p) (d : ZMod p) (j : Fin 5) :
    ∃ z, code r d z ∧ ∀ i, i ≠ j → z i = bit (d*(r j-r i)) := by
  let f (i) := bit (d*(r j-r i))
  let z (i) := if i = j then ∑ l ∈ Finset.univ.erase j, f l else f i
  have hz (i) (h : i ≠ j) : z i = f i := ite_eq_right h
  refine ⟨z,⟨?_,r j,fun i hi => hz i (fun e => hi (congrArg r e.symm))⟩,hz⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sum_congr rfl (fun i (hi : i ∈ Finset.univ.erase j) =>
      hz i (Finset.mem_erase.mp hi).1)]
  simp [z,CharTwo.add_self_eq_zero]

theorem ordinary (hd : d ≠ 0) (h : IsSquare (d * ∏ i, (x-r i)))
    (hn : d * ∏ i, (x-r i) ≠ 0) : code r d (fun i => bit (d*(x-r i))) := by
  refine ⟨?_,x,fun _ _ => rfl⟩
  have hx := right_ne_zero_of_mul hn
  have hg (i) : x-r i ≠ 0 := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)
  have he := zero_bit.mpr h
  rw [bit_mul hd hx,bit_prod _ _ (fun i _ => hg i)] at he
  simp only [bit_mul hd (hg _),Finset.sum_add_distrib,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,CharTwo.add_self_eq_zero] at he ⊢
  exact he

theorem single (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (i : Fin 5) :
    ∃ z, code r d z ∧ z i ≠ 0 := by
  by_contra! h
  let S := Finset.univ.erase i
  let a (j : Fin 5) := d*(r j-r i)
  have hi : Function.Injective a := fun _ _ he =>
    hr (sub_left_inj.mp (mul_left_cancel₀ hd he))
  have hc : (S.image a).card = 4 := by rw [Finset.card_image_of_injective _ hi]; simp [S]
  have hs (u) (hu : u ∈ S.image a) : u ≠ 0 ∧ IsSquare u := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    have he := (Finset.mem_erase.mp hj).1
    obtain ⟨z,hz,hb⟩ := branch r d j
    exact ⟨mul_ne_zero hd (sub_ne_zero.mpr (hr.ne he)),zero_bit.mp ((hb _ he.symm).symm.trans (h _ hz))⟩
  obtain ⟨u,hu,hv⟩ := four_squares hp _ hc hs
  rw [Finset.prod_image hi.injOn] at hv
  let x := r i + u/d
  have he : d*(x-r i) = u := by unfold x; field_simp; ring
  have hm (j : Fin 5) : u-a j = d*(x-r j) := by unfold a; linear_combination -he
  have hp' : u*(∏ j ∈ S, (u-a j)) = d^4*(d*∏ j, (x-r j)) := by
    simp_rw [hm]
    rw [Finset.prod_mul_distrib,Finset.prod_const,show S.card = 4 by simp [S],
      ← Finset.mul_prod_erase _ (fun j => x-r j) (Finset.mem_univ i)]
    change u * (d^4 * _) = d^4 * (d * ((x-r i) * ∏ j ∈ S, (x-r j)))
    rw [← he]
    ring
  have hn := mul_ne_zero (nz_of_ns hu) (nz_of_ns hv)
  have hz : IsSquare (u * ∏ j ∈ S, (u-a j)) := by
    rw [← zero_bit,bit_mul (nz_of_ns hu) (nz_of_ns hv),bit_one hu,bit_one hv,CharTwo.add_self_eq_zero]
  rw [hp'] at hz hn
  have ht := zero_bit.mpr hz
  rw [bit_mul (pow_ne_zero _ hd) (right_ne_zero_of_mul hn),
    zero_bit.mpr (show IsSquare (d^4) by rw [show (4:ℕ) = 2*2 from rfl,pow_mul]; exact IsSquare.sq _),
    zero_add] at ht
  have hw := h _ (ordinary hd (zero_bit.mp ht) (right_ne_zero_of_mul hn))
  rw [he,bit_one hu] at hw
  exact one_ne_zero hw

end TwistCompatibility.Genus2.MumfordV6.Residue
