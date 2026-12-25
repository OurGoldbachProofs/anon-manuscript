import TwistCompatibility.Elliptic.Restriction
import TwistCompatibility.Elliptic.Boundary.Assembly

noncomputable section
namespace TwistCompatibility.Elliptic.Restoration
open TwistCompatibility.Upstream.Graph (Data)
open Boundary (V F vec Isotropic form localSpace offset profile profile_length
  move decode CoversRank outer)
open Module

theorem test_nonzero {T : Boundary.Profile} {s : Boundary.Codes} (ht : T ∈ Boundary.fullTests)
    (hs : s ∈ T) (j : ℕ) (hj : j ∈ s) : vec j ≠ 0 := by
  suffices 0 < j ∧ j < 256 from fun hz =>
    this.1.ne' (Boundary.vec_inj this.2 (by decide : 0 < 256) (hz.trans Boundary.vec_zero.symm))
  rcases List.mem_append.mp ht with ht|ht
  · have h : ∀ U ∈ Boundary.firstTests.map (fun t => t.map (fun u => u.erase 0)),
        ∀ u ∈ U, ∀ i ∈ u, 0 < i ∧ i < 256 := by decide +kernel
    exact h T ht s hs j hj
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨x,hx,y,hy,rfl,h,_⟩ := Boundary.plane_valid s hu
  have hz : x ^^^ y < 256 := Nat.xor_lt_two_pow (show x < 2^8 from hx) (show y < 2^8 from hy)
  simp [Boundary.planeOK] at h
  simp [Boundary.triple] at hj
  omega

variable {k n : ℕ}

/-- A normalized descent problem. The chosen coordinates at a place act on
valuation and unit simultaneously. The offset support condition is the only
information about the odd part of the root used in the line argument. -/
structure Model (k n : ℕ) where
  D : Data F k
  f : Fin k → F
  a : Fin n ↪ Fin k
  P : Menu D
  i : Fin 112
  t : Label
  start : Starts P a
  finish : Ends P a
  support : ¬ outer t → (∃ j, f (a j) ≠ 0) ∨ Reject D f P a

namespace Model
variable (M : Model k n)

def rules (z : Fin k → F) : Rules M.D := fun i => M.P i (z i)
def L (j : Label) : Submodule F V :=
  localSpace ((profile M.i.val)[j.val]'(by rw [profile_length];exact j.isLt))

def rank (j : Label) (z : Fin k → F) :=
  score M.D M.f (M.rules z) (M.L (offset M.t j))

open scoped Classical in
def normalized : Finset Label :=
  Finset.univ.filter fun j => ∃ z, score M.D M.f (M.rules z) (M.L j) ≤ 1

def achievable : Finset Label := M.normalized.map (move M.t)

theorem normalized_iff (j : Label) :
    j ∈ M.normalized ↔ ∃ z, score M.D M.f (M.rules z) (M.L j) ≤ 1 := by
  classical
  simp [normalized]

theorem achievable_iff (l : Label) : l ∈ M.achievable ↔ ∃ z, M.rank l z ≤ 1 := by
  rw [achievable,Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change ∃ z, score M.D M.f (M.rules z) (M.L (offset M.t (offset M.t j))) ≤ 1
    rw [Boundary.offset_involutive]
    exact (M.normalized_iff _).mp hj
  · exact fun h => ⟨_,(M.normalized_iff _).mpr h,Boundary.offset_involutive _ _⟩

theorem cover {m : Fin 256} (hm : decode m.val = M.normalized)
    {U : Submodule F V} {z : Fin k → F} (h : Avoid M.D M.f U (M.rules z)) :
    ∃ W : Isotropic 4, CoversRank W M.i m.val ∧ ∀ y ∈ U, y ≠ 0 → y ∉ W.val := by
  have h0 := avoids_defect h
  refine ⟨⟨image M.D M.f (M.rules z),half _ _ _ h0,isotropic _ _ _⟩,?_,fun _ u n =>
    avoids_vec h u n⟩
  intro j hj hs
  have hj' : j < 8 := by rwa [profile_length] at hj
  apply (Boundary.decode_mem _ ⟨j,hj'⟩).mp
  rw [hm,M.normalized_iff]
  refine ⟨z,?_⟩
  rw [score_formula,h0,zero_add]
  exact hs

theorem line {U : Submodule F V}
    (hm : ∀ v, v ∈ U ↔ ∃ t ∈ 0 :: ([36] : Boundary.Codes), v = vec t)
    (hu : ∀ x ∈ U, ∀ y ∈ U, form x y = 0) (ht : ¬ outer M.t) :
    ∃ z, Avoid M.D M.f U (M.rules z) := by
  by_cases h : ∃ j, M.f (M.a j) ≠ 0
  · obtain ⟨z,s,hs,hz⟩ := Boundary.lineWitness (cut M.D M.a) (M.f ∘ M.a) h
    obtain rfl := List.mem_singleton.mp hs
    exact choose M.start M.finish hz hm hu
  have hr := (M.support ht).resolve_left h
  push Not at h
  exact choosePrivate M.start M.finish h hr hm hu

theorem large : Large M.achievable := by
  obtain ⟨m,h⟩ := Boundary.all_masks.surjective M.normalized
  change decode m.val = M.normalized at h
  rw [achievable,← h]
  apply Boundary.shifted_large
  · intro T ht
    obtain ⟨z,s,hs,hz⟩ := Boundary.avoidFull (cut M.D M.a) (M.f ∘ M.a) T ht
    obtain ⟨U,hm,hu⟩ := Boundary.testSpace ht hs
    obtain ⟨w,hw⟩ := choose M.start M.finish hz hm hu
    obtain ⟨W,hc,hw'⟩ := M.cover h (z:=w) hw
    exact ⟨W,hc,s,hs,fun j hj =>
      hw' _ ((hm _).mpr ⟨j,List.mem_cons_of_mem _ hj,rfl⟩) (test_nonzero ht hs j hj)⟩
  · intro ht
    obtain ⟨U,hm,hu⟩ := Boundary.lineSpace
    obtain ⟨z,hz⟩ := M.line hm hu ht
    obtain ⟨W,hc,hw⟩ := M.cover h hz
    exact ⟨W,hc,hw _ ((hm _).mpr ⟨36,by simp,rfl⟩) (by decide +kernel)⟩

theorem five :
    5 ≤ M.achievable.card ∧ (M.achievable.card = 5 →
      (Finset.univ \ M.achievable).card = 3 ∧ ∀ j ∉ M.achievable, outer j) := by
  have h := M.large
  refine ⟨h.1,fun he => ⟨?_,?_⟩⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),he,Finset.card_univ,Fintype.card_fin]
  · intro l hl
    exact (show ∀ j : Label, j ∉ middle → outer j by unfold outer; decide +kernel)
      l (fun u => hl (h.2 he u))

variable {k' n' k'' n'' : ℕ}
theorem three (N : Model k' n') (O : Model k'' n'') :
    ∃ l x y z, M.rank l x ≤ 1 ∧ N.rank l y ≤ 1 ∧ O.rank l z ≤ 1 := by
  obtain ⟨l,h⟩ := three_curves M.large N.large O.large
  simp only [Finset.mem_inter,achievable_iff] at h
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,⟨z,hz⟩⟩ := h
  exact ⟨l,x,y,z,hx,hy,hz⟩
end Model

end TwistCompatibility.Elliptic.Restoration
