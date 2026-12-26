import TwistCompatibility.Genus2.MumfordV6.Four

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Elliptic.Odd
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {u v w : ZMod p}

theorem zero_bit {a : ZMod p} : bit a = 0 ↔ IsSquare a := by
  unfold bit
  split <;> simp_all

theorem bit_prod {I : Type*} (s : Finset I) (f : I → ZMod p)
    (hf : ∀ i ∈ s, f i ≠ 0) : bit (∏ i ∈ s, f i) = ∑ i ∈ s, bit (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,bit_mul (hf _ (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr (fun j hj => hf _ (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj))]

theorem bit_eq_one {a : ZMod p} : bit a = 1 ↔ ¬ IsSquare a := by
  unfold bit
  split <;> simp_all

theorem bit_quot (hu : u ≠ 0) (hv : v ≠ 0) :
    bit (u/v) = bit u + bit v := by
  have h := bit_mul (div_ne_zero hu hv) hv
  rw [div_mul_cancel₀ _ hv] at h
  rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem four_nonsquares (hp : p ≠ 2) (s : Finset (ZMod p))
    (hc : s.card = 4) (hs : ∀ a ∈ s, ¬IsSquare a) :
    ∃ x : ZMod p, ¬IsSquare (∏ a ∈ s, (x^2-a)) := by
  let M := (Fintype.equivFinOfCardEq (α := s) (n := 4) (by simp [hc])).symm
  let a := fun i : Fin 4 => (M i).val
  have hi : Function.Injective a := Subtype.val_injective.comp M.injective
  have hn (i : Fin 4) : ¬IsSquare (a i) := hs _ (M i).property
  obtain ⟨x,hx⟩ := four hp (hn 0) (hn 1) (hn 2) (hn 3) (by simp [hi.eq_iff])
  refine ⟨x,?_⟩
  rw [← Finset.prod_coe_sort,← Equiv.prod_comp M]
  simpa [Fin.prod_univ_succ,a,mul_assoc] using hx

/-- A nonsquare argument can be chosen so that the product of its
differences from any four distinct nonzero squares is nonsquare. -/
theorem four_squares (hp : p ≠ 2) (s : Finset (ZMod p))
    (hc : s.card = 4) (hs : ∀ a ∈ s, a ≠ 0 ∧ IsSquare a) :
    ∃ x : ZMod p, ¬IsSquare x ∧ ¬IsSquare (∏ a ∈ s, (x-a)) := by
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  have hu' := nz_of_ns hu
  have hi : Function.Injective (fun a : ZMod p => a/u) :=
    fun _ _ h => (div_left_inj₀ hu').mp h
  let S := s.image (fun a => a/u)
  have hh : S.card = 4 := (Finset.card_image_of_injective _ hi).trans hc
  have hs' (y) (hy : y ∈ S) : ¬ IsSquare y := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    rw [← bit_eq_one,bit_quot (hs a ha).1 hu',zero_bit.mpr (hs a ha).2,bit_one hu,zero_add]
  obtain ⟨z,hz⟩ := four_nonsquares hp S hh hs'
  have hn : ¬IsSquare (∏ a ∈ s, (u*z^2-a)) := by
    intro hg
    apply hz
    unfold S
    rw [Finset.prod_image hi.injOn]
    have he (a : ZMod p) : z^2-a/u = (u*z^2-a)/u := by field_simp
    simp_rw [he]
    rw [Finset.prod_div_distrib,Finset.prod_const,hc]
    exact hg.div (by rw [show (4:ℕ) = 2*2 from rfl,pow_mul]; exact IsSquare.sq _)
  have hz' : z ≠ 0 := by
    intro h
    apply hn
    simp only [h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_sub]
    have ht : IsSquare (∏ a ∈ s, a) := by
      rw [← zero_bit,bit_prod s (fun a => a) (fun a ha => (hs a ha).1)]
      exact Finset.sum_eq_zero fun a ha => zero_bit.mpr (hs a ha).2
    have he : (∏ a ∈ s, -a) = (-1 : ZMod p)^4 * ∏ a ∈ s, a := by
      rw [← hc,← Finset.prod_const,← Finset.prod_mul_distrib]
      simp
    rw [he]
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
    exact (IsSquare.sq _).mul ht
  refine ⟨u*z^2,?_,hn⟩
  rw [← bit_eq_one,bit_mul hu' (pow_ne_zero _ hz'),bit_one hu,zero_bit.mpr (IsSquare.sq _),add_zero]

end TwistCompatibility.Genus2.MumfordV6.Residue
