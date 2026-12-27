module

public import SymmetricTableauxAndCodingBounds.CodGolayDistance
public import SymmetricTableauxAndCodingBounds.CodPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Golay


open Coding Finset

abbrev Short := {i : Pos // i ≠ .inl 1}

def puncture : Word →ₗ[Bit] (Short → Bit) where
  toFun w i := w i.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def shorter := LinearMap.range (puncture.comp encode)

lemma length_23 : Fintype.card Short = 23 := by
  change Fintype.card {i : Pos // ¬ i = .inl 1} = 23
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,length_24]

lemma delete_distance (x y : Word) :
    hammingDist (puncture x) (puncture y) + (if x (.inl 1) ≠ y (.inl 1) then 1 else 0)
      = hammingDist x y := by
  rw [hammingDist,hammingDist,card_filter,card_filter]
  have h := sum_erase_add univ (fun i => if x i ≠ y i then 1 else (0 : ℕ)) (mem_univ (.inl 1))
  rw [sum_subtype _ (p:=fun i => i ≠ .inl 1) (by simp)] at h
  exact h

lemma puncture_inj : Function.Injective (puncture.comp encode) := by
  intro u v h
  apply injective
  by_contra ne
  have hm := min_distance.1 _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ ne
  rw [← delete_distance] at hm
  change puncture (encode u) = puncture (encode v) at h
  rw [h,hammingDist_self] at hm
  split at hm <;> omega

theorem dimension_shorter : Module.finrank Bit shorter = 12 := by
  rw [shorter,LinearMap.finrank_range_of_inj puncture_inj,Module.finrank_pi,Fintype.card_fin]

theorem card_shorter : (words shorter).card = 4096 := by
  have he : words shorter = univ.image (puncture.comp encode) := by
    ext w
    simp [shorter,LinearMap.mem_range]
  rw [he,card_image_of_injective _ puncture_inj,card_univ]
  simp [Half,Index,Bit,ZMod.card]

theorem separated_shorter : Separated (words shorter) 7 := by
  intro x hx y hy hxy
  obtain ⟨u,rfl⟩ := mem_words.mp hx
  obtain ⟨v,rfl⟩ := mem_words.mp hy
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at hxy ⊢
  have h := min_distance.1 (encode u) ⟨_,rfl⟩ (encode v) ⟨_,rfl⟩
    (fun e => hxy (congrArg puncture e))
  rw [← delete_distance] at h
  split at h <;> omega

theorem seven_attained : ∃ x ∈ shorter, hammingNorm x = 7 := by
  refine ⟨puncture (encode (Pi.single 1 1)),⟨_,rfl⟩,?_⟩
  have h := delete_distance (encode (Pi.single 1 1)) 0
  rw [map_zero,hammingDist_zero_right,hammingDist_zero_right,weight_row,
    ite_eq_left (by simp [systematic]),ite_eq_right (by decide)] at h
  omega

theorem perfect_of_equality {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : Finset (ι → Bit)} (hs : Separated C 7)
    (he : C.card * volume (Fintype.card ι) 2 3 = 2^Fintype.card ι) (z : ι → Bit) :
    listSize C z 3 = 1 := by
  have h : ∑ y, listSize C y 3 = ∑ _ : ι → Bit, 1 := by
    rw [listSize_sum,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fun,ZMod.card]
    exact he
  exact (sum_eq_sum_iff_of_le (fun y _ => packing_local hs (t:=3)
    (by decide) y)).mp h z (mem_univ z)

theorem perfect (z : Short → Bit) : listSize (words shorter) z 3 = 1 := by
  refine perfect_of_equality separated_shorter ?_ z
  rw [length_23,card_shorter]
  decide +kernel

theorem extended_gap : (words code).card * volume 24 2 3 < 2^24 := by
  rw [cardinality]
  decide +kernel

end SymmetricTableauxAndCodingBounds.Golay
