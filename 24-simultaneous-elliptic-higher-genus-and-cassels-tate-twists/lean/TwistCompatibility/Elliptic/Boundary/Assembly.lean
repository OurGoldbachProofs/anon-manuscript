import TwistCompatibility.Elliptic.Boundary.AllTests
import TwistCompatibility.Elliptic.Compatibility

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open Module

/-- Permuting signs and multiplying odd units modulo eight are independently
implemented by XOR on the label bits. -/
def offset (t i : Label) : Label :=
  ⟨t.val ^^^ i.val, Nat.xor_lt_two_pow (show t.val < 2^3 from t.isLt)
    (show i.val < 2^3 from i.isLt)⟩

def outer (t : Label) : Prop := t.val % 4 = 0 ∨ t.val % 4 = 3

theorem offset_involutive : ∀ t i, offset t (offset t i) = i := by decide +kernel

theorem offset_product : ∀ t i,
    2*((offset t i).val%4)+1 = ((2*(t.val%4)+1)*(2*(i.val%4)+1))%8 ∧
    (offset t i).val/4 = (t.val/4 + i.val/4)%2 := by decide +kernel

theorem offset_middle : ∀ t i, (t.val % 4 = 0 ∨ t.val % 4 = 3) → i ∈ middle →
    (offset t i).val%4 = 1 ∨ (offset t i).val%4 = 2 := by decide +kernel

def move (t : Label) : Label ↪ Label :=
  ⟨offset t, Function.LeftInverse.injective (offset_involutive t)⟩

def decode (m : ℕ) : Finset Label :=
  ((List.finRange 8).filter (fun i => m.testBit i.val)).toFinset

theorem decode_mem (m : ℕ) (i : Label) : i ∈ decode m ↔ m.testBit i.val = true := by
  simp [decode]

theorem decode_size (m : ℕ) : (decode m).card = mass m := by
  rw [decode, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), mass]
  rw [show List.range 8 = (List.finRange 8).map Fin.val by decide +kernel, List.filter_map, List.length_map]
  rfl

theorem all_masks : Function.Bijective (fun m : Fin 256 => decode m.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · apply Bool.eq_iff_iff.mpr
      have h' : decode a.val = decode b.val := h
      exact (decode_mem a.val ⟨j,hj⟩).symm.trans (h' ▸ (decode_mem b.val ⟨j,hj⟩))
    have h8 : 256 ≤ 2^j := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 8 ≤ j)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le h8), Nat.testBit_lt_two_pow (b.isLt.trans_le h8)]
  · rw [Fintype.card_finset, Fintype.card_fin,Fintype.card_fin]
    decide

/-- The unit shift can move an omitted unit outside the outer pair only
when the extra line test is available. -/
theorem shifted_large (i : Fin 112) (t : Label) (m : Fin 256)
    (h : ∀ T ∈ fullTests, passRank i m.val T)
    (line : ¬outer t → ∃ W : Isotropic 4, CoversRank W i m.val ∧ vec 36 ∉ W.val) :
    Large ((decode m.val).map (move t)) := by
  have hc := exact_constraint i m.val m.isLt h
  unfold Large
  rw [Finset.card_map,decode_size]
  refine ⟨hc.1.1,?_⟩
  intro hm j hj
  have ho : outer t := by
    by_contra hn
    obtain ⟨W,hw,hnw⟩ := line hn
    exact hnw (hc.2 hm W hw)
  refine Finset.mem_map.mpr ⟨offset t j, (decode_mem _ _).mpr ?_,offset_involutive _ _⟩
  by_contra! hbad
  have he := (hc.1.2 hm).2 (offset t j) (by simpa using hbad)
  have hm' := offset_middle t j ho hj
  omega

theorem profile_length (i : Fin 112) : (profile i.val).length = 8 := by
  have h := List.all_eq_true.mp profile_test _ (List.mem_map.mpr ⟨i.val,
    List.mem_range.mpr i.isLt,rfl⟩)
  simp only [goodProfile,Bool.and_eq_true] at h
  exact eq_of_beq h.1

/-- Arguments represent all the odd-place choices. A new choice may be
used at each test. The real order is already part of the profile. -/
structure Response (Z : Type) where
  i : Fin 112
  t : Label
  defect : Z → ℕ
  boundary : Z → Isotropic 4

namespace Response
variable {Z : Type} (R : Response Z)

def score (j : Label) (z : Z) : ℕ :=
  R.defect z + finrank F ↥((R.boundary z).val ⊓
    localSpace ((profile R.i.val)[j.val]'(by rw [profile_length]; exact j.isLt)))

def normalized : Finset Label := by
  classical
  exact Finset.univ.filter fun j => ∃ z, R.score j z ≤ 1

def achievable : Finset Label := R.normalized.map (move R.t)

theorem normalized_mem (j : Label) : j ∈ R.normalized ↔ ∃ z, R.score j z ≤ 1 := by
  classical
  simp [normalized]

theorem achievable_mem (l : Label) :
    l ∈ R.achievable ↔ ∃ z, R.score (offset R.t l) z ≤ 1 := by
  rw [achievable,Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change ∃ z, R.score (offset R.t (offset R.t j)) z ≤ 1
    rw [offset_involutive]
    exact (R.normalized_mem _).mp hj
  · exact fun h => ⟨_,(R.normalized_mem _).mpr h,offset_involutive _ _⟩

def testWitness : Prop :=
  ∀ T ∈ fullTests, ∃ z, R.defect z = 0 ∧ ∃ s ∈ T, ∀ x ∈ s, vec x ∉ (R.boundary z).val

def lineWitness : Prop :=
  ¬outer R.t → ∃ z, R.defect z = 0 ∧ vec 36 ∉ (R.boundary z).val

theorem large (h : R.testWitness) (hl : R.lineWitness) : Large R.achievable := by
  obtain ⟨m,he⟩ := all_masks.surjective R.normalized
  change decode m.val = R.normalized at he
  have covers_zero (z : Z) (hz : R.defect z = 0) : CoversRank (R.boundary z) R.i m.val := by
    intro j hj hjr
    have h8 : j < 8 := by rwa [profile_length] at hj
    apply (decode_mem _ ⟨j,h8⟩).mp
    rw [he,R.normalized_mem]
    exact ⟨z,by simpa only [score,hz,zero_add] using hjr⟩
  rw [achievable,← he]
  apply shifted_large R.i
  · intro T ht
    obtain ⟨z,hz,hw⟩ := h T ht
    exact ⟨_,covers_zero z hz,hw⟩
  · intro hn
    obtain ⟨z,hz,hw⟩ := hl hn
    exact ⟨_,covers_zero z hz,hw⟩

theorem three {X Y : Type} (S : Response X) (T : Response Y)
    (hr : R.testWitness) (lr : R.lineWitness)
    (hs : S.testWitness) (ls : S.lineWitness)
    (ht : T.testWitness) (lt : T.lineWitness) :
    ∃ j x y z, R.score (offset R.t j) x ≤ 1 ∧ S.score (offset S.t j) y ≤ 1 ∧
      T.score (offset T.t j) z ≤ 1 := by
  obtain ⟨j,h⟩ := three_curves (R.large hr lr) (S.large hs ls) (T.large ht lt)
  simp only [Finset.mem_inter,achievable_mem] at h
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,⟨z,hz⟩⟩ := h
  exact ⟨j,x,y,z,hx,hy,hz⟩

end Response
end TwistCompatibility.Elliptic.Boundary
