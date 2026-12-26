import TwistCompatibility.Elliptic.Dyadic.Calculation
import TwistCompatibility.Elliptic.Instances.OddImage
import TwistCompatibility.Elliptic.Global

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic

open Module Submodule
open Boundary (F V Pair Codes localSpace imageSet form vec)
open TwistCompatibility.Upstream.Graph (Data)

theorem baseline_dimension : finrank F (localSpace baseline) = 4 := by
  rw [← Descent.rowSpace_eq,← Genus2.Curves.rank_span 8 baseline (by decide +kernel)]
  decide +kernel

def W₀ : Boundary.Isotropic 4 :=
  ⟨localSpace baseline,baseline_dimension,Descent.local_iso baseline (by decide +kernel)⟩

theorem span_exact : (W₀.val : Set V) = imageSet spanCodes := by
  have hs : ∀ x ∈ baseline, x ∈ spanCodes := by decide +kernel
  have he : localSpace baseline = localSpace spanCodes := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hs x hx,rfl⟩
    · rw [baseline_dimension]
      exact (Boundary.dimension spanCodes (Boundary.closed_span baseline)
        (by decide +kernel) 4 (by decide +kernel)).symm
  change (localSpace baseline : Set V) = _
  rw [he]
  exact Boundary.localSpace_eq _ (Boundary.closed_span baseline)

section UnitPlanes
open Restoration
variable {k : Nat} (D : Data F k) (f : Fin k → F)

def unitPlanes : Rules D := fun i => units (D.e i)

theorem no_defect : defect D f (unitPlanes D) = 0 := by
  have hk : sol D f (unitPlanes D) ⊓ LinearMap.ker (out D f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply out_zero D f x _ (LinearMap.mem_ker.mp hx.2)
    exact funext fun i => (loc_unit D f x i).mp ((sol_iff _ _ _ _).mp hx.1 i)
  rw [defect,hk,finrank_bot]

/-- At any number of unit places only the two signs and the two valuations
at two remain. These give precisely the four stated columns. -/
theorem unit_image : Restoration.image D f (unitPlanes D) = W₀.val := by
  have incl (h c : Pair) : Restoration.pack 0 0 h c ∈ Restoration.image D f (unitPlanes D) := by
    refine ⟨(0,h,c),(sol_iff _ _ _ _).mpr (fun i => (loc_unit D f _ _).mpr rfl),?_⟩
    simp [out,TwistCompatibility.Upstream.Graph.row]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    simp only [baseline,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [show vec 4 = Restoration.pack 0 0 0 ![1,0] by decide +kernel]
      exact incl _ _
    · rw [show vec 32 = Restoration.pack 0 0 0 ![0,1] by decide +kernel]
      exact incl _ _
    · rw [show vec 67 = Restoration.pack 0 0 ![1,0] 0 by decide +kernel]
      exact incl _ _
    · rw [show vec 152 = Restoration.pack 0 0 ![0,1] 0 by decide +kernel]
      exact incl _ _
  · rw [W₀.property.1,half _ _ _ (no_defect D f)]

theorem unit_score (L : Submodule F V) :
    Restoration.score D f (unitPlanes D) L = finrank F ↥(W₀.val ⊓ L) := by
  rw [score_formula,no_defect,unit_image,zero_add]

end UnitPlanes

theorem membership_bit (s : Codes) (x : Nat) :
    (membership s).testBit x = true ↔ x ∈ s := by
  induction s with
  | nil => simp [membership]
  | cons y ys ih =>
    change (2^y ||| membership ys).testBit x = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons,eq_comm (a := y)]

theorem exponent_eq (i : Fin 112) (s : Codes) (hs : s ∈ Boundary.profile i.val) :
    exponent s = finrank F ↥(W₀.val ⊓ localSpace s) := by
  have hk := (Boundary.profile_space i s hs).1
  have hb := (Boundary.profile_good i s hs).1
  let t := s.filter (membership spanCodes).testBit
  have he : (↑(W₀.val ⊓ localSpace s : Submodule F V) : Set V) = imageSet t := by
    rw [Submodule.coe_inf,span_exact,Boundary.localSpace_eq _ hk]
    ext v
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
      have hbound : ∀ a ∈ spanCodes, a < 256 := by decide +kernel
      have hxy := Boundary.vec_inj (hb y hy) (hbound x hx) he
      subst y
      exact ⟨x,List.mem_filter.mpr ⟨hy,(membership_bit _ _).mpr hx⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨h,h'⟩ := List.mem_filter.mp hx
      exact ⟨⟨x,(membership_bit _ _).mp h',rfl⟩,⟨x,h,rfl⟩⟩
  have ht := Boundary.number_subspace (W₀.val ⊓ localSpace s)
  rw [he,Boundary.number t (fun x hx => hb x (List.mem_filter.mp hx).1)] at ht
  change t.eraseDups.length.log2 = _
  rw [ht,Nat.log2_two_pow]

def virtual (i : Fin 112) (t : Label) : Boundary.Response Unit where
  i := i
  t := t
  defect _ := 0
  boundary _ := W₀

def virtualRank (i : Fin 112) (t l : Label) :=
  (virtual i t).score (Boundary.offset t l) ()

theorem row_rank (i : Fin 112) (t l : Label) :
    (row i.val)[t.val ^^^ l.val]? = some (virtualRank i t l) := by
  have h : (Boundary.offset t l).val < (Boundary.profile i.val).length := by
    rw [Boundary.profile_length]
    exact (Boundary.offset t l).isLt
  change (row i.val)[(Boundary.offset t l).val]? = _
  rw [row,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,
    exponent_eq i _ (List.getElem_mem h)]
  simp only [virtualRank,Boundary.Response.score,virtual,zero_add]
  rfl

end TwistCompatibility.Elliptic.Dyadic
