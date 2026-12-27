import HigherAndOddCasselsTate.Primary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Primary
open AddSubgroup Module
noncomputable section

variable {G : Type} [AddCommGroup G] {a b : ℕ}

def twice (G : Type) [AddCommGroup G] : G →+ G :=
  AddMonoidHom.mk' (fun x => (2:ℕ) • x) (fun _ _ => smul_add _ _ _)

lemma twice_size (G : Type) [AddCommGroup G] :
    Nat.card G = Nat.card (twice G).range * Nat.card (twice G).ker := by
  rw [card_eq_card_quotient_mul_card_addSubgroup (twice G).ker]
  exact congrArg (· * _) (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (twice G)).toEquiv)

lemma in_kernel (h : ∀ x : G, (4:ℕ) • x = 0) :
    (twice G).range ≤ (twice G).ker := by
  rintro x ⟨y,rfl⟩
  change (2:ℕ) • (2:ℕ) • y = 0
  rw [← mul_smul]
  exact h y

abbrev Binary (n : ℕ) := Fin n → ZMod 2
abbrev Quaternary (n : ℕ) := Fin n → ZMod 4

/-- Choose lifts only for the basis of the image, never a linear section
of multiplication by two. -/
lemma lift_basis [Module (ZMod 4) G] (e : Binary a ≃+ (twice G).range) :
    ∃ f : Quaternary a →+ G, ∀ z ∈ (twice G).range, ∃ x, twice G (f x) = z := by
  classical
  have lift (i : Fin a) : ∃ y, twice G y = (e (Pi.single i 1)).val :=
    (e (Pi.single i 1)).property
  choose y hy using lift
  let f : Quaternary a →+ G := AddMonoidHom.mk' (fun x => ∑ i, x i • y i)
    (fun u v => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib])
  refine ⟨f,?_⟩
  intro z hz
  obtain ⟨v,hv⟩ := e.surjective ⟨z,hz⟩
  refine ⟨fun i => (v i).val,?_⟩
  change twice G (∑ i, ((v i).val : ZMod 4) • y i) = z
  have eq : ∑ i, (v i).val • (Pi.single i 1 : Binary a) = v := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  have r := congrArg ((twice G).range.subtype ∘ e) eq
  simp only [Function.comp_apply,hv,map_sum,map_nsmul,subtype_apply] at r
  simp only [Nat.cast_smul_eq_nsmul,map_sum,map_nsmul,hy]
  exact r

lemma supplement {H : Type} [AddCommGroup H] [Module (ZMod 2) H] [Finite H]
    (j : Binary a →+ H) (inj : Function.Injective j) (count : Nat.card H = 2^(a+b)) :
    ∃ g : Binary b →+ H, ∀ z : H, ∃ v w, j v + g w = z := by
  let _ : Module.Finite (ZMod 2) H := Module.Finite.of_finite
  let l := j.toZModLinearMap 2
  obtain ⟨T,ht⟩ := l.range.exists_isCompl
  have hd : finrank (ZMod 2) H = a+b := by
    have e := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H)
    rw [Nat.card_zmod] at e
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (e.symm.trans count)
  have d : finrank (ZMod 2) T = b := by
    have e := Submodule.finrank_add_eq_of_isCompl ht
    rw [LinearMap.finrank_range_of_inj (show Function.Injective l from inj),
      finrank_pi,Fintype.card_fin,hd] at e
    omega
  let g := LinearEquiv.ofFinrankEq (R := ZMod 2) (Binary b) T
    (by rw [finrank_pi,Fintype.card_fin,d])
  refine ⟨T.subtype.toAddMonoidHom.comp g.toAddEquiv.toAddMonoidHom,fun z => ?_⟩
  have mem : z ∈ l.range ⊔ T := by rw [ht.sup_eq_top]; trivial
  obtain ⟨_,⟨v,rfl⟩,w,hw,e⟩ := Submodule.mem_sup.mp mem
  obtain ⟨u,hu⟩ := g.surjective ⟨w,hw⟩
  refine ⟨v,u,?_⟩
  change l v + (g u).val = z
  rw [hu]; exact e

lemma assemble (h : ∀ x : G, (4:ℕ) • x = 0)
    (size : Nat.card (twice G).ker = 2^(a+b)) (im : Nat.card (twice G).range = 2^a) :
    Nonempty (G ≃+ (Quaternary a × Binary b)) := by
  have sub := in_kernel h
  let _ : Finite (twice G).ker := Nat.finite_of_card_ne_zero (by rw [size]; positivity)
  let _ : Finite (twice G).range := Nat.finite_of_card_ne_zero (by rw [im]; positivity)
  have imk (x : (twice G).range) : (2:ℕ) • x = 0 := Subtype.ext (sub x.property)
  obtain ⟨e⟩ := elementary imk a im
  let _ : Module (ZMod 4) G := AddCommGroup.zmodModule h
  obtain ⟨f,hf⟩ := lift_basis e.symm
  have ker (x : (twice G).ker) : (2:ℕ) • x = 0 := Subtype.ext x.property
  let _ : Module (ZMod 2) (twice G).ker := AddCommGroup.zmodModule ker
  let j := (inclusion sub).comp e.symm.toAddMonoidHom
  obtain ⟨g,hg⟩ := supplement (b := b) j ((inclusion_injective sub).comp e.symm.injective) size
  let u : Quaternary a × Binary b →+ G :=
    AddMonoidHom.mk' (fun v => f v.1 + (g v.2).val)
      (fun v w => by simp only [Prod.fst_add,Prod.snd_add,map_add,coe_add]; abel)
  refine ⟨(AddEquiv.ofBijective u ((Nat.bijective_iff_surjective_and_card u).mpr ⟨?_,?_⟩)).symm⟩
  · intro z
    obtain ⟨x,hx⟩ := hf _ ⟨z,rfl⟩
    have hk : z - f x ∈ (twice G).ker := by rw [AddMonoidHom.mem_ker,map_sub,hx,sub_self]
    obtain ⟨v,w,eq⟩ := hg ⟨_,hk⟩
    have hv : (j v).val ∈ (twice G).range := (e.symm v).property
    obtain ⟨y,hy⟩ := hf _ hv
    have ex : (j v).val + (g w).val = z - f x := congrArg Subtype.val eq
    refine ⟨(x + (2:ℕ) • y,w),?_⟩
    change f (x + (2:ℕ) • y) + (g w).val = z
    change (2:ℕ) • f y = _ at hy
    rw [map_add,map_nsmul,hy,add_assoc,ex,add_sub_cancel]
  · rw [twice_size G,im,size,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,
      Nat.card_fin,Nat.card_zmod,Nat.card_zmod,pow_add,← mul_assoc,← mul_pow]
    rfl

theorem four_shape (primary : ∀ x : G, ∃ n : ℕ, (2^n:ℕ) • x = 0)
    (first : Nat.card (layer 2 0 G) = 2^(a+b)) (second : Nat.card (layer 2 1 G) = 2^a)
    (third : Nat.card (layer 2 2 G) = 1) :
    Nonempty (G ≃+ (Quaternary a × Binary b)) := by
  have h (x : G) : (4:ℕ) • x = 0 := by
    obtain ⟨n,hn⟩ := primary x
    exact from_empty third x n hn
  have k : layer 2 0 G = (twice G).ker := by
    ext z
    exact ⟨fun e => e.1,fun e => ⟨e,z,by simp⟩⟩
  have i : layer 2 1 G = (twice G).range := by
    ext z
    change ((2:ℕ) • z = 0 ∧ ∃ y, ((2:ℕ)^1) • y = z) ↔ _
    rw [pow_one]
    exact ⟨fun e => e.2,fun e => ⟨in_kernel h e,e⟩⟩
  exact assemble h (k ▸ first) (i ▸ second)

end
end Primary

end HigherAndOddCasselsTate
