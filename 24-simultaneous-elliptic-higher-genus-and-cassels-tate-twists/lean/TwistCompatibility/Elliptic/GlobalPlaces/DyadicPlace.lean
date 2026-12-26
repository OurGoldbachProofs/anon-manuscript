import TwistCompatibility.Elliptic.GlobalPlaces.OddPlace

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open Normalized (part_odd)
open Boundary (offset)
open TwistCompatibility.Elliptic.Dyadic (classify layer representative)
open DyadicPadic (cl2 Hit Rep)

variable (E : Normalized.Curve) {l : Label} {q : ℕ}

def width : Fin 2 := ⟨E.ν,by unfold Normalized.Curve.ν; omega⟩

def index : Fin 56 :=
  classify (width E) (E.depth 2-E.other 2) (Nat.sub_pos_of_lt E.deeper) E.u

theorem multiplier_odd : Odd (E.u : ℤ) := by
  have h := E.parameters.2.2.1
  exact Int.odd_iff.mpr (by omega)

theorem signed_ne (hq : q.Prime) (l : Label) : Redei.signed l q ≠ 0 := by
  unfold Redei.signed
  split <;> simp [hq.ne_zero]

theorem unit_product (hr : q % 8 = Redei.qResidue l) :
    (twist E (Redei.signed l q) * (Normalized.oddPart E.K : ℤ)) % 8 =
      (Redei.unit (offset E.shift l) : ℤ) := by
  have ht : Redei.unit (offset E.shift l) = Redei.unit E.shift * Redei.unit l % 8 :=
    (Boundary.offset_product E.shift l).1
  have he : twist E (Redei.signed l q) * (Normalized.oddPart E.K : ℤ) =
      (if E.neg then -(Normalized.oddPart E.K : ℤ) else (Normalized.oddPart E.K : ℤ)) *
        Redei.signed l q := by unfold twist; split <;> ring
  have hu : (if E.neg then -(Normalized.oddPart E.K : ℤ) else (Normalized.oddPart E.K : ℤ)) % 8 =
      (Redei.unit E.shift : ℤ) := by
    have := Nat.odd_iff.mp (part_odd E.K)
    rw [E.shifted_unit]
    split <;> omega
  rw [he,Int.mul_emod,hu,Redei.residue_signed hr,ht,Int.natCast_emod,Int.natCast_mul]
  rfl

theorem sign_product (hq : q.Prime) (l : Label) :
    0 < twist E (Redei.signed l q) ↔ (offset E.shift l).val < 4 := by
  have hi := (Boundary.offset_product E.shift l).2
  have hn := (offset E.shift l).isLt
  have hl := l.isLt
  have hp := hq.pos
  generalize (offset E.shift l).val = i at *
  unfold Normalized.Curve.shift at hi
  unfold twist Redei.signed
  cases he : E.neg <;> simp [he] at hi ⊢ <;> split <;> omega

def lowerRoot (d : ℤ) := (((2:ℤ)^E.ν * (d*Normalized.oddPart E.K) : ℤ) : ℚ_[2])

def upperRoot (d : ℤ) :=
  (((2:ℤ)^(E.ν+(E.depth 2-E.other 2)) * (d*Normalized.oddPart E.H) : ℤ) : ℚ_[2])

theorem same_ratio (d : ℤ) (ho : Odd (d*Normalized.oddPart E.K)) :
    Rep (E.ν+(E.depth 2-E.other 2)) (upperRoot E d)
      ((E.u:ℤ)*(d*Normalized.oddPart E.K)) := by
  have he : ((E.u * Normalized.oddPart E.K : ℕ) : ZMod 8) =
      (Normalized.oddPart E.H : ZMod 8) := by
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast] using E.ratio
  rw [Nat.cast_mul] at he
  refine ⟨(multiplier_odd E).mul ho,↑(d*(Normalized.oddPart E.H : ℤ)),?_,?_⟩
  · rw [map_intCast,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Int.cast_natCast,← he,mul_left_comm]
  unfold upperRoot
  push_cast
  rfl

theorem square_scale (d : ℤ) {a b c : DyadicPadic.Cl2}
    : Hit (↑(d*E.H:ℤ)) (↑(d*E.K:ℤ)) a b c ↔
    Hit (upperRoot E d) (lowerRoot E d) a b c := by
  obtain ⟨z,hk,hh⟩ := E.roots
  have hz : z ≠ 0 := by intro he; apply E.Kpos; rw [hk,he]; simp
  have he₁ : (z : ℚ_[2])^2 * upperRoot E d = (↑(d*E.H:ℤ)) := by
    rw [hh]
    unfold upperRoot
    rw [pow_add]
    push_cast
    ring
  have he₂ : (z : ℚ_[2])^2 * lowerRoot E d = (↑(d*E.K:ℤ)) := by
    rw [hk]
    unfold lowerRoot
    push_cast
    ring
  rw [← he₁,← he₂,← DyadicPadic.scale_iff (Nat.cast_ne_zero.mpr hz)]

theorem two_iff (hq : q.Prime) (hr : q % 8 = Redei.qResidue l) (x : Pair) :
    localPair 2 x ∈ localImage 2 (twist E (Redei.signed l q)*E.H)
      (twist E (Redei.signed l q)*E.K) ↔
    localPair 2 x ∈ layer (index E) (Redei.unit (offset E.shift l)) := by
  let d := twist E (Redei.signed l q)
  let D : ℤ := d*Normalized.oddPart E.K
  have hr' : D % 8 = (Redei.unit (offset E.shift l) : ℤ) := unit_product E hr
  have ho : Odd D := by
    unfold Redei.unit at hr'
    exact Int.odd_iff.mpr (by omega)
  have hu : representative D = Redei.unit (offset E.shift l) := by
    unfold representative
    rw [hr']
    simp
  have hk : Rep E.ν (lowerRoot E d) D := DyadicPadic.rep_int E.ν ho
  have hh := same_ratio E d ho
  rw [two_membership (twist_distinct E (signed_ne hq l))]
  dsimp only
  have hv := DyadicPadic.distinct hh hk (by have : E.other 2 < E.depth 2 := E.deeper; omega)
  rw [square_scale,← DyadicPadic.range_iff hv,
    DyadicPadic.table_iff (v := width E) (t := E.depth 2 - E.other 2)
    (Nat.sub_pos_of_lt E.deeper) hh hk (multiplier_odd E),and_iff_right (by
      exact CharTwo.add_self_eq_zero _),localPair_two,← hu]
  rfl

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
