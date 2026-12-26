import TwistCompatibility.Elliptic.GlobalPlaces.Reading

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

local notation "F" => ZMod 2

structure Distinct (h k : ℤ) : Prop where
  left : h ≠ 0
  right : k ≠ 0
  apart : h ≠ k

variable {p : ℕ} [Fact p.Prime] {h k : ℤ}

theorem Distinct.cast (s : Distinct h k) (p : ℕ) [Fact p.Prime] :
    Odd.Distinct (h : ℚ_[p]) k :=
  ⟨Int.cast_ne_zero.mpr s.left, Int.cast_ne_zero.mpr s.right,
    fun e => s.apart (Int.cast_injective e)⟩

def packOdd (a b : Odd.Class) := oddCode a + 4*oddCode b

def packedOdd (h k : ℚ_[p]) (P : Odd.Point h k) :=
  packOdd (Odd.kummerMap h k P).1 (Odd.kummerMap h k P).2.1

def packedTwo (h k : ℚ_[2]) (P : Odd.Point h k) :=
  DyadicPadic.pack (DyadicPadic.kummerMap2 h k P).1 (DyadicPadic.kummerMap2 h k P).2.1

/-- Packed first and second coordinates of points, with the third recovered by trace. -/
def localImage (p : ℕ) [Fact p.Prime] (h k : ℤ) : Set ℕ :=
  if p = 2 then Set.range (packedTwo h k) else Set.range (packedOdd (h : ℚ_[p]) k)

def criterion (p : ℕ) [Fact p.Prime] (h k : ℤ) (z : ℕ) : Prop :=
  if p = 2 then ∃ a b, DyadicPadic.Hit h k a b (a+b) ∧ z = DyadicPadic.pack a b
  else ∃ a b, Odd.Hit (h : ℚ_[p]) k a b (a+b) ∧ z = packOdd a b

theorem finite_iff (s : Distinct h k) (p : ℕ) [Fact p.Prime] (z : ℕ) :
    z ∈ localImage p h k ↔ criterion p h k z := by
  unfold localImage criterion
  split
  · constructor
    · rintro ⟨P,rfl⟩
      unfold packedTwo
      generalize ht : DyadicPadic.kummerMap2 h k P = t
      obtain ⟨u,v,w⟩ := t
      have hm := (DyadicPadic.range_iff (s.cast 2)).mp ⟨P,ht⟩
      exact ⟨u,v,by rwa [← DyadicPadic.third (DyadicPadic.trace_zero hm)],rfl⟩
    rintro ⟨a,b,t,rfl⟩
    obtain ⟨P,hP⟩ := (DyadicPadic.range_iff (s.cast 2)).mpr t
    exact ⟨P,by rw [packedTwo,hP]⟩
  rename_i hp
  constructor
  · rintro ⟨P,rfl⟩
    unfold packedOdd
    generalize ht : Odd.kummerMap (h : ℚ_[p]) k P = t
    obtain ⟨u,v,w⟩ := t
    have hm := (Odd.range_iff hp (s.cast p)).mp ⟨P,ht⟩
    exact ⟨u,v,by rwa [← Odd.last_eq (Odd.trace_zero hm)],rfl⟩
  rintro ⟨a,b,t,rfl⟩
  obtain ⟨P,hP⟩ := (Odd.range_iff hp (s.cast p)).mpr t
  exact ⟨P,by rw [packedOdd,hP]⟩

theorem odd_minus (hp : p ≠ 2) : (Odd.bit (-1 : ZMod p)).val = p/2%2 := by
  have ht := cl_unit_int (a := -1) (p := p) (by simp)
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [Int.cast_neg,Int.cast_one,Odd.mn,Redei.symbol_minus ho] at ht
  rw [(Prod.mk.inj ht).2,Redei.minus]
  rw [Nat.odd_iff] at ho
  split
  · rw [ZMod.val_one]
    omega
  rw [ZMod.val_zero]
  omega

theorem odd_hilbert_code (hp : p ≠ 2) (x y : Odd.Class) :
    (Odd.symbol (Odd.bit (-1 : ZMod p)) x y).val = hilbert p (oddCode x) (oddCode y) := by
  simp only [hilbert,beq_iff_eq,hp,↓reduceIte,← odd_minus hp]
  generalize Odd.bit (-1 : ZMod p) = e
  revert x y e
  decide +kernel

theorem val_add (x y : F) : (x+y).val = x.val ^^^ y.val := by
  revert x y
  decide

theorem odd_cross (hp : p ≠ 2) (a b f g : Odd.Class) :
    cross p (packOdd a b) (packOdd f g) =
      (Restoration.hilbert (Odd.bit (-1 : ZMod p)) (Odd.columns a b) (Odd.columns f g)).val := by
  have hu : ∀ x y : Odd.Class, packOdd x y % 4 = oddCode x := by decide +kernel
  have hv : ∀ x y : Odd.Class, packOdd x y / 4 = oddCode y := by decide +kernel
  simp only [cross,radix,beq_iff_eq,hp,↓reduceIte,hu,hv,← odd_hilbert_code hp,← val_add]
  congr 1
  simp [Odd.symbol,Odd.columns,Restoration.hilbert,Upstream.Graph.pair]
  ring

theorem two_cross (a b f g : DyadicPadic.Cl2) :
    cross 2 (DyadicPadic.pack a b) (DyadicPadic.pack f g) =
      (DyadicPadic.cross a b f g).val := by
  have hu : ∀ x y : DyadicPadic.Cl2, DyadicPadic.pack x y % 8 = DyadicPadic.code x := by
    decide +kernel
  have hv : ∀ x y : DyadicPadic.Cl2, DyadicPadic.pack x y / 8 = DyadicPadic.code y := by
    decide +kernel
  simp only [cross,radix,beq_iff_eq,↓reduceIte,hu,hv,← DyadicPadic.hilbert_code,← val_add,
    DyadicPadic.cross,DyadicPadic.symm f b]

theorem image_orthogonal (s : Distinct h k) {z w : ℕ} (hz : z ∈ localImage p h k)
    (hw : w ∈ localImage p h k) : cross p z w = 0 := by
  unfold localImage at hz hw
  by_cases hp : p = 2
  · subst p
    rw [ite_eq_left rfl] at hz hw
    obtain ⟨P,rfl⟩ := hz
    obtain ⟨Q,rfl⟩ := hw
    rw [packedTwo,packedTwo,two_cross,DyadicPadic.kummer_pair (s.cast 2)]
    rfl
  rw [ite_eq_right hp] at hz hw
  obtain ⟨P,rfl⟩ := hz
  obtain ⟨Q,rfl⟩ := hw
  rw [packedOdd,packedOdd,odd_cross hp,Odd.kummer_pair hp (s.cast p)]
  rfl

theorem packed_bound {z : ℕ} (hz : z ∈ localImage p h k) : z < radix p ^ 2 := by
  unfold localImage at hz
  simp only [radix,beq_iff_eq]
  split at hz
  · rename_i hp
    obtain ⟨P,rfl⟩ := hz
    rw [ite_eq_left hp]
    exact DyadicPadic.pack_lt _ _
  rename_i hp
  obtain ⟨P,rfl⟩ := hz
  rw [ite_eq_right hp]
  exact (by decide +kernel : ∀ a b : Odd.Class, packOdd a b < 4^2) _ _

theorem zero_image (p : ℕ) [Fact p.Prime] (h k : ℤ) : 0 ∈ localImage p h k := by
  unfold localImage
  split <;> exact ⟨none,rfl⟩

theorem image_xor (s : Distinct h k) {z w : ℕ} (hz : z ∈ localImage p h k)
    (hw : w ∈ localImage p h k) : z ^^^ w ∈ localImage p h k := by
  rw [finite_iff s] at hz hw ⊢
  unfold criterion at *
  by_cases hp : p = 2
  · rw [ite_eq_left hp] at hz hw ⊢
    obtain ⟨a,b,m,rfl⟩ := hz
    obtain ⟨f,g,n,rfl⟩ := hw
    refine ⟨a+f,b+g,?_,(DyadicPadic.pack_add a b f g).symm⟩
    rw [add_add_add_comm]
    exact DyadicPadic.add_hit (s.cast 2) m n
  rw [ite_eq_right hp] at hz hw ⊢
  obtain ⟨a,b,m,rfl⟩ := hz
  obtain ⟨f,g,n,rfl⟩ := hw
  refine ⟨a+f,b+g,?_,?_⟩
  · rw [add_add_add_comm]
    exact Odd.add_hit hp (s.cast p) m n
  exact (by decide +kernel : ∀ a b f g : Odd.Class,
    packOdd a b ^^^ packOdd f g = packOdd (a+f) (b+g)) _ _ _ _

end TwistCompatibility.Elliptic.GlobalPlaces
