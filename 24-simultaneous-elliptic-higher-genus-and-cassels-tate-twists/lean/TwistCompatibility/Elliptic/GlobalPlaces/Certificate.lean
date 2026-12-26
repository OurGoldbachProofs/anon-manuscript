import TwistCompatibility.Elliptic.GlobalPlaces.Finite

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces
open Descent

variable {p : ℕ} [Fact p.Prime] {h k x : ℤ} {z : ℕ}

theorem odd_quarter (a : ℚ_[p]) (ha : a ≠ 0) : Odd.cl (a / 4) = Odd.cl a := by
  have hf : (4 : ℚ_[p]) ≠ 0 := by norm_num
  have ht := Odd.cl_mul (div_ne_zero ha hf) hf
  rwa [div_mul_cancel₀ _ hf,Odd.cl_square hf ⟨2,by norm_num⟩,add_zero,eq_comm] at ht

theorem ordinary_odd (hp : p ≠ 2) (hx : x ≠ 0) (hh : x-4*h ≠ 0) (hk : x-4*k ≠ 0)
    (ht : reading p x ^^^ reading p (x-4*h) ^^^ reading p (x-4*k) = 0) :
    criterion p h k (reading p x + radix p * reading p (x-4*h)) := by
  simp only [criterion,reading,radix,beq_iff_eq,hp,↓reduceIte,← oddCode_add] at ht ⊢
  have hw : Odd.cl (x : ℚ_[p]) + Odd.cl ((↑(x-4*h:ℤ)) : ℚ_[p]) +
      Odd.cl ((↑(x-4*k:ℤ)) : ℚ_[p]) = 0 := oddCode_inj ht
  refine ⟨Odd.cl (x : ℚ_[p]),Odd.cl ((↑(x-4*h:ℤ)) : ℚ_[p]),?_,rfl⟩
  rw [← Odd.last_eq hw]
  refine Or.inr ⟨(x : ℚ_[p])/4,hw,fun _ => (odd_quarter _ (Int.cast_ne_zero.mpr hx)).symm,?_,?_⟩
  · intro _
    rw [show (x : ℚ_[p])/4-h = ((↑(x-4*h:ℤ)) : ℚ_[p])/4 by push_cast; ring,
      odd_quarter _ (Int.cast_ne_zero.mpr hh)]
  intro _
  rw [show (x : ℚ_[p])/4-k = ((↑(x-4*k:ℤ)) : ℚ_[p])/4 by push_cast; ring,
    odd_quarter _ (Int.cast_ne_zero.mpr hk)]

theorem ordinary_two (hx : x ≠ 0) (hh : x-4*h ≠ 0) (hk : x-4*k ≠ 0)
    (ht : reading 2 x ^^^ reading 2 (x-4*h) ^^^ reading 2 (x-4*k) = 0) :
    criterion 2 h k (reading 2 x + radix 2 * reading 2 (x-4*h)) := by
  open DyadicPadic in
    simp only [criterion,reading,radix,beq_iff_eq,↓reduceIte,← code_add] at ht ⊢
  have hw : DyadicPadic.cl2 x + DyadicPadic.cl2 (x-4*h:ℤ) + DyadicPadic.cl2 (x-4*k:ℤ) = 0 :=
    DyadicPadic.code_inj ht
  refine ⟨DyadicPadic.cl2 x,DyadicPadic.cl2 (x-4*h:ℤ),?_,rfl⟩
  rw [← DyadicPadic.third hw]
  refine Or.inr ⟨(x : ℚ_[2])/4,hw,fun _ =>
    (DyadicPadic.quarter (Int.cast_ne_zero.mpr hx)).symm,?_,?_⟩
  · intro _
    rw [show (x : ℚ_[2])/4-h = ((↑(x-4*h:ℤ)) : ℚ_[2])/4 by push_cast; ring,
      DyadicPadic.quarter (Int.cast_ne_zero.mpr hh)]
  intro _
  rw [show (x : ℚ_[2])/4-k = ((↑(x-4*k:ℤ)) : ℚ_[2])/4 by push_cast; ring,
    DyadicPadic.quarter (Int.cast_ne_zero.mpr hk)]

/-- Integer numerator for an ordinary point with abscissa x/4. -/
def sample (p : ℕ) (h k x : ℤ) : Option ℕ :=
  let a := sc p x
  let b := sc p (x-4*h)
  let c := sc p (x-4*k)
  if a < radix p ∧ b < radix p ∧ c < radix p ∧ a ^^^ b ^^^ c = 0
  then some (a + radix p*b) else none

theorem sample_sound (s : Distinct h k) (hs : sample p h k x = some z) :
    z ∈ localImage p h k := by
  simp only [sample] at hs
  split at hs
  · rename_i ht
    obtain ⟨a,b,c,e⟩ := ht
    obtain ⟨hx,hu⟩ := sc_sound a
    obtain ⟨hh,hv⟩ := sc_sound b
    obtain ⟨hk,hw⟩ := sc_sound c
    obtain rfl := Option.some.inj hs
    rw [← hu,← hv,← hw] at e
    rw [finite_iff s,← hu,← hv]
    by_cases hp : p = 2
    · subst p
      exact ordinary_two hx hh hk e
    exact ordinary_odd hp hx hh hk e
  contradiction

def generators (p : ℕ) (h k : ℤ) := if p = 2 then dyadic h k else odd p h k

def allowed (p : ℕ) (h k : ℤ) (z : ℕ) : Bool :=
  decide (z < radix p ^ 2) && (generators p h k).all fun w => cross p z w == 0

def samples (p : ℕ) (h k : ℤ) (xs : List ℤ) := 0 :: xs.filterMap (sample p h k)

/-- The first inclusion tests the equations used in the mask. The second
one supplies an actual point for each word satisfying those equations. -/
def verified (p : ℕ) (h k : ℤ) (xs : List ℤ) : Bool :=
  let ws := samples p h k xs
  (generators p h k).all (fun w => ws.contains w) &&
    (List.range (radix p ^ 2)).all fun z => !allowed p h k z || ws.contains z

theorem samples_subset (s : Distinct h k) {xs : List ℤ} (hz : z ∈ samples p h k xs) :
    z ∈ localImage p h k := by
  rcases List.mem_cons.mp hz with rfl|hz
  · exact zero_image p h k
  obtain ⟨x,_,he⟩ := List.mem_filterMap.mp hz
  exact sample_sound s he

theorem verified_iff (s : Distinct h k) {xs : List ℤ} (hc : verified p h k xs = true) (z : ℕ) :
    z ∈ localImage p h k ↔ allowed p h k z = true := by
  simp only [verified,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true,Bool.not_eq_true'] at hc
  constructor
  · intro hz
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq]
    exact ⟨packed_bound hz,fun w hw => image_orthogonal s hz (samples_subset s (hc.1 w hw))⟩
  intro hz
  have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp hz).1
  exact samples_subset s ((hc.2 z (List.mem_range.mpr hl)).resolve_left (by simp [hz]))

end TwistCompatibility.Elliptic.GlobalPlaces
