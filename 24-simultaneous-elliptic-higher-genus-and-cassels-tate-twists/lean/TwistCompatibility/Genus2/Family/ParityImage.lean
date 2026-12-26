import TwistCompatibility.Genus2.Family.ParityImageReadout

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open Module Submodule
local notation "𝔹" => ZMod 2

/-- The sign at infinity, or the uniformizer bit at a finite place. -/
def leadingDigit (p : ℕ) : Fin 3 := if p = 0 then 0 else if p = 2 then 2 else 1

theorem leading_column (p j : ℕ) :
    column p j (leadingDigit p) = if p = j then 1 else 0 := by
  by_cases hp : p = 0
  · subst p
    by_cases hj : j = 0
    · subst j
      rfl
    simp [column,digit,columnCode,leadingDigit,realIndex,hj,Ne.symm hj,show ¬(j : ℤ) < 0 by omega]
  by_cases hq : p = 2
  · subst p
    by_cases hj : j = 2
    · subst j
      rfl
    have h (z : Fin 4) : z.val.testBit 2 = false := Nat.testBit_lt_two_pow z.isLt
    simp [column,digit,columnCode,leadingDigit,hj,Ne.symm hj,h]
  by_cases he : p = j
  · subst j
    simp only [column,digit,columnCode,leadingDigit,hp,hq,↓reduceIte]
    rfl
  have h (z : Fin 2) : z.val.testBit 1 = false := Nat.testBit_lt_two_pow z.isLt
  simp [column,digit,columnCode,leadingDigit,hp,hq,he,h]

theorem recover (d : ℤ) (S : Finset ℕ) (x : Restricted ↥S × Restricted ↥S)
    (p : ↥S) (a : Fin 4) :
    branchDigit (signature d p.val) a (leadingDigit p.val) (imageMap d S x p) =
      sourceBasis (x.1 p,x.2 p) a := by
  rw [branchDigit_apply,readout_image,Finset.sum_apply,Finset.sum_eq_single p]
  · simp [leading_column]
  · intro j _ h
    have he : p.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    simp [leading_column,he]
  · simp

theorem image_injective (d : ℤ) (S : Finset ℕ) : Function.Injective (imageMap d S) := by
  intro x y he
  have h (p : ↥S) : (x.1 p,x.2 p) = (y.1 p,y.2 p) := by
    apply sourceBasis.injective
    funext a
    rw [← recover d S x p a,← recover d S y p a,he]
  exact Prod.ext (funext fun p => (Prod.mk.inj (h p)).1) (funext fun p => (Prod.mk.inj (h p)).2)

/-- In every scalar digit the two generators of the fixed plane are 3 and 8. -/
theorem fixed_digits (w : Place) (k : Fin 3) {x : Local w} (hx : x ∈ fixed w) :
    branchDigit w 0 k x = branchDigit w 1 k x ∧ branchDigit w 2 k x = 0 := by
  unfold fixed rowSpace at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,hn,rfl⟩ := hz
    change n ∈ w.B at hn
    obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hn
    have hi := List.mem_range.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · rw [shifted_digit w 0 k (by decide) hi,shifted_digit w 1 k (by decide) hi,
        shifted_digit w 2 k (by decide) hi]
      split <;> exact ⟨rfl,rfl⟩
    · rw [shifted_digit w 0 k (by decide) hi,shifted_digit w 1 k (by decide) hi,
        shifted_digit w 2 k (by decide) hi]
      split <;> exact ⟨rfl,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1,hx.2,hy.1,hy.2]
  | smul a x _ hx => simp [hx.1,hx.2]

theorem fixed_iff (d : ℤ) (S : Finset ℕ) (x : Restricted ↥S × Restricted ↥S) :
    imageMap d S x ∈ productSpace (fun p : ↥S => signature d p.val) Place.B ↔ x.2 = 0 := by
  constructor
  · intro hx
    funext p a
    have hm : imageMap d S x p ∈ fixed (signature d p.val) :=
      Submodule.mem_pi.mp hx p (Set.mem_univ _)
    have h := fixed_digits _ (leadingDigit p.val) hm
    rw [recover,recover,recover] at h
    simp [sourceBasis] at h
    fin_cases a
    · exact h.1
    · exact h.2
  · intro h
    apply Submodule.mem_pi.mpr
    intro p _
    rw [imageMap,LinearMap.pi_apply,LinearMap.coprod_apply,h,map_zero,add_zero]
    exact fixed_localization _ _ _

theorem image_fixed (d : ℤ) (S : Finset ℕ) :
    finrank 𝔹 (LinearMap.range (imageMap d S) ⊓ productSpace (fun p : ↥S => signature d p.val)
      Place.B : Submodule 𝔹 (Ambient (fun p : ↥S => signature d p.val))) = S.card * 2 := by
  let L := LinearMap.inl 𝔹 (Restricted ↥S) (Restricted ↥S)
  have he : LinearMap.range (imageMap d S) ⊓ productSpace (fun p : ↥S => signature d p.val)
      Place.B = LinearMap.range ((imageMap d S).comp L) := by
    ext v
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      have hz := (fixed_iff d S x).mp hx
      exact ⟨x.1,congrArg (imageMap d S) (Prod.ext rfl hz.symm)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨L x,rfl⟩,(fixed_iff d S (L x)).mpr rfl⟩
  have hi : Function.Injective ((imageMap d S).comp L) :=
    (image_injective d S).comp LinearMap.inl_injective
  rw [he,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype]
  simp

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
