import TwistCompatibility.Elliptic.GlobalPlaces.Coordinates
import TwistCompatibility.Elliptic.GlobalPlaces.Rules

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open TwistCompatibility.Elliptic.Odd (columns closeColumns)
open Normalized (Kind Order)

variable {p : ℕ} [Fact p.Prime] {x y : Odd.Class}

theorem swapped {a b : ℚ_[p]} :
    Odd.Hit a b x y (x+y) ↔
    Odd.Hit b a x (x+y) (x+(x+y)) := by
  rw [← add_assoc,Odd.twice,zero_add]
  exact ⟨Odd.swap_hit,Odd.swap_hit⟩

theorem translated {a b : ℚ_[p]} :
    Odd.Hit a b x y (x+y) ↔
    Odd.Hit (b-a) (-a) y (x+y) (y+(x+y)) := by
  rw [add_left_comm,Odd.twice,add_zero]
  constructor
  · intro h
    apply Odd.swap_hit
    apply Odd.shift_hit
    rwa [neg_neg,sub_neg_eq_add,sub_add_cancel]
  exact fun h => Odd.shift_hit (Odd.swap_hit h)

def move (o : Order) (x y : Odd.Class) : Restoration.Local :=
  (Normalized.basis o (columns x y).1, Normalized.basis o (columns x y).2)

theorem changes (x y : Odd.Class) :
    move .original x y = columns x y ∧ move .second x y = columns x (x+y) ∧
    move .last x y = columns y (x+y) ∧ move .second x y = closeColumns x y ∧
    move .original x y = closeColumns x (x+y) ∧ move .transposed x y = closeColumns y (x+y) := by
  have h₁ : y + (x+y) = x := by rw [add_left_comm,Odd.twice,add_zero]
  have h₂ : x + (x+y) = y := by rw [← add_assoc,Odd.twice,zero_add]
  have hm (a b : Odd.Class) : closeColumns a b = columns a (a+b) := rfl
  refine ⟨rfl,rfl,?_,rfl,?_,?_⟩
  · rw [add_comm]
    rfl
  · rw [hm,h₂]
    rfl
  rw [hm,h₁]
  rfl

variable (E : Normalized.Curve)

theorem aligned (d : ℚ_[p]) (x y : Odd.Class) :
    ∃ a b, (Odd.Hit (d*(E.H:ℚ_[p])) (d*(E.K:ℚ_[p])) x y (x+y) ↔
        Odd.Hit (d*((E.positions p).2.1 : ℚ_[p]))
      (d*((E.positions p).2.2 : ℚ_[p])) a b (a+b)) ∧
      move (E.order p) x y =
        if p ∣ E.H ∧ p ∣ E.K then columns a b else closeColumns a b := by
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆⟩ := changes x y
  have hp := (Fact.out : p.Prime)
  simp only [Normalized.Curve.order,Normalized.Curve.positions]
  by_cases h : E.depth p > E.other p
  · simp only [ite_eq_left h]
    refine ⟨x,y,Iff.rfl,?_⟩
    split
    · exact t₁
    rename_i hg
    have ha : p ∣ E.H := by
      by_contra hh
      simp [Normalized.Curve.depth,Nat.factorization_eq_zero_of_not_dvd hh] at h
    have hb : ¬p ∣ E.K := fun ht => hg ⟨ha,ht⟩
    rw [ite_eq_right hb,ite_eq_left ha]
    exact t₄
  simp only [ite_eq_right h]
  by_cases g : E.other p > E.depth p
  · simp only [ite_eq_left g]
    refine ⟨x,x+y,swapped,?_⟩
    split
    · exact t₂
    have hb : p ∣ E.K := by
      by_contra hh
      simp [Normalized.Curve.other,Nat.factorization_eq_zero_of_not_dvd hh] at g
    rw [ite_eq_left hb]
    exact t₅
  simp only [ite_eq_right g,Int.cast_sub,Int.cast_neg,Int.cast_natCast,mul_sub,mul_neg]
  refine ⟨y,x+y,translated,?_⟩
  split
  · exact t₃
  rename_i hg
  unfold Normalized.Curve.depth Normalized.Curve.other at h g
  have ha : ¬p ∣ E.H := by
    intro he
    have ht := hp.factorization_pos_of_dvd E.Hpos he
    have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ E.K from fun hf => hg ⟨he,hf⟩)
    omega
  have hb : ¬p ∣ E.K := by
    intro he
    have ht := hp.factorization_pos_of_dvd E.Kpos he
    have hz := Nat.factorization_eq_zero_of_not_dvd ha
    omega
  rw [ite_eq_right ha,ite_eq_right hb]
  exact t₆

theorem mask {d : ℤ} (he : p ∈ E.places) (hd : (d : ZMod p) ≠ 0)
    : Odd.Hit ((d : ℚ_[p])*(E.H:ℚ_[p])) ((d : ℚ_[p])*(E.K:ℚ_[p])) x y (x+y) ↔
    fits (Redei.minus p) (E.kind p) (Redei.symbol d p) (move (E.order p) x y) := by
  obtain ⟨a,b,hm,ht⟩ := aligned (p:=p) E d x y
  have h := adjacent E p
  have hp := (E.prime p he).2
  rw [hm,ht,Normalized.Curve.kind]
  by_cases hc : p ∣ E.H ∧ p ∣ E.K
  · rw [common_one E hc] at h
    simp only [hc]
    exact star_iff hp h hd
  have hs := single_pair E he hc
  rw [hs.1] at h
  simp only [hc,↓reduceIte]
  exact node_iff hp h hs.2 hd

def twist (d : ℤ) : ℤ := if E.neg then -d else d

theorem twist_ne {d : ℤ} (hd : d ≠ 0) : twist E d ≠ 0 := by unfold twist; split <;> simp [hd]

theorem twist_distinct {d : ℤ} (hd : d ≠ 0) :
    Distinct (twist E d*E.H) (twist E d*E.K) :=
  ⟨mul_ne_zero (twist_ne E hd) (Int.natCast_ne_zero.mpr E.Hpos),
   mul_ne_zero (twist_ne E hd) (Int.natCast_ne_zero.mpr E.Kpos),
   fun h => E.distinct (Int.ofNat_injective (mul_left_cancel₀ (twist_ne E hd) h))⟩

theorem unit_twist {d : ℤ} (hd : (d : ZMod p) ≠ 0) : ((twist E d) : ZMod p) ≠ 0 := by
  unfold twist
  split <;> simp [hd]

theorem twist_symbol {d : ℤ} (hp : p ≠ 2) (hd : (d : ZMod p) ≠ 0) :
    Redei.symbol (twist E d) p = Redei.symbol d p + if E.neg then Redei.minus p else 0 := by
  unfold twist
  split
  · have h := cl_unit_int (p := p) (a := -d) (by simp [hd])
    rw [Int.cast_neg,Odd.cl_neg (Odd.nonzero_norm (norm_unit hd)),Odd.mn,minus_eq hp,
      cl_unit_int hd,Prod.mk_add_mk,add_comm (Redei.minus p)] at h
    exact (Prod.mk.inj h).2.symm
  rw [add_zero]

def symbols (d : ℤ) : ↥E.places → Bit := fun i => Redei.symbol d i.val

theorem in_places (i : Fin E.places.card) : E.p i ∈ E.places := (E.places.equivFin.symm i).property

theorem odd_entry (v : Restoration.X E.places.card) (i : Fin E.places.card) [Fact (E.p i).Prime] :
    move (E.order (E.p i)) (Odd.cl ((vector E v).1 : ℚ_[E.p i]))
        (Odd.cl ((vector E v).2 : ℚ_[E.p i])) = Restoration.loc E.core E.f i v := by
  simp only [vector,move,at_odd,columns]
  have h (u : Boundary.Pair) : ![u 0,u 1] = u := by ext j; fin_cases j <;> rfl
  rw [h,h]
  rfl

theorem indexed {d : ℤ} (hd : d ≠ 0) (hu : ∀ p ∈ E.places, (d : ZMod p) ≠ 0)
    (v : Restoration.X E.places.card) :
    v ∈ Restoration.sol E.core E.f (E.model.rules (E.encode (symbols E d))) ↔
    ∀ i : Fin E.places.card, ∀ [Fact (E.p i).Prime], localPair (E.p i) (vector E v) ∈
      localImage (E.p i) (twist E d*E.H) (twist E d*E.K) := by
  refine (Restoration.sol_iff _ _ _ _).trans (forall_congr' fun i => ?_)
  have hp := E.prime_index i
  let inst : Fact (E.p i).Prime := ⟨hp.1⟩
  have ht := odd_membership hp.2 (twist_distinct E hd) (vector E v)
  simp only [Int.cast_mul,Int.cast_natCast,mask E (in_places E i)
    (unit_twist E (hu _ (in_places E i)))] at ht
  rw [odd_entry,twist_symbol E hp.2 (hu _ (in_places E i)),fits,add_assoc,add_comm
    (if E.neg then Redei.minus (E.p i) else 0)] at ht
  exact ⟨fun h _ => ht.mpr h,fun h => ht.mp (@h inst)⟩

theorem installed {d : ℤ} (hd : d ≠ 0) (hu : ∀ p ∈ E.places, (d : ZMod p) ≠ 0)
    {v : Restoration.X E.places.card} (hm : Everywhere (twist E d*E.H) (twist E d*E.K)
      (vector E v)) :
    v ∈ Restoration.sol E.core E.f (E.model.rules (E.encode (symbols E d))) :=
  (indexed E hd hu v).mpr fun i _ => hm.2 (E.p i)

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
