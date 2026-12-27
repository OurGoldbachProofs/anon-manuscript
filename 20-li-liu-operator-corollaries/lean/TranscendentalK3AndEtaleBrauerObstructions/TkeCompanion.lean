import TranscendentalK3AndEtaleBrauerObstructions.TkeFamily
import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionRamified

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Family
open Surface
variable {L : List ℕ} {p : ℕ} [Fact p.Prime]

theorem constantSplit (h : Factors L) (nd : L.Nodup) (e : Even L.length) :
    Nonempty (QAlg (L.prod : ℚ_[p]) 2 ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) ↔ p ∉ L := by
  have nm : (L.prod:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr h.nonzero
  rw [split_iff_norm nm (by norm_num)]
  constructor
  · rintro ⟨s,t,eq⟩ hp
    have pr := (h p hp).1
    have m : (L.prod:ℤ_[p]).valuation=1 :=
      (nat_val _).trans (Nat.factorization_eq_one_of_squarefree (h.squarefree nd) pr (List.dvd_prod hp))
    have b : ¬ IsSquare (PadicInt.toZMod (2:ℤ_[p])) := by rw [map_ofNat]; exact two_nonsquare (h p hp).2
    apply ramified_not_norm m b s t
    rw [PadicInt.coe_natCast,show ((2:ℤ_[p]):ℚ_[p]) = 2 by simpa using PadicInt.coe_natCast (p := p) 2]
    exact eq
  intro hp
  by_cases h2 : p=2
  · subst p
    have r : eight (L.prod:ℤ_[2]) = ↑(L.prod % 8) := by rw [map_natCast]; simp
    obtain ⟨s,hs⟩ := Ternary.dyadic_one (x := L.prod) (by rw [r,evenResidue h e]; decide)
    have sq : IsSquare (L.prod:ℚ_[2]) := ⟨s,by rw [← sq,← PadicInt.coe_pow,hs,PadicInt.coe_natCast]⟩
    obtain ⟨x,y,hy⟩ := split_value nm sq 2
    exact ⟨x,y,hy.symm⟩
  have ne : PadicInt.toZMod (L.prod:ℤ_[p]) ≠ 0 := by
    rw [map_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact fun g => hp (h.mem Fact.out g)
  have unit : IsUnit (L.prod:ℤ_[p]) := by rwa [Ne,Ternary.mod_zero,not_not] at ne
  obtain ⟨x,y,g⟩ := norm_unit (Ternary.two_unit h2) unit (fun t => (h2 t).elim)
  rw [PadicInt.coe_natCast,show ((2:ℤ_[p]):ℚ_[p]) = 2 by simpa using PadicInt.coe_natCast (p := p) 2] at g
  exact ⟨x,y,g.symm⟩

/-- Odd residue uses the atlas. The companion uses a constant algebra. -/
def Parameters {K : Type*} [Field K] (M : ℕ) (u v x y z t : K) : Prop :=
  if M%8 = 5 then Atlas (M:K) u v x y z t else t=2

theorem chart {K : Type*} [Field K] [CharZero K] (h : Factors L) {u v x y z : K}
    (p : Equations (mode L.prod) (L.prod:K) 1 0 u v x y z) (nz : Nonzero u v x y z) :
    ∃ t, Parameters L.prod u v x y z t ∧ IsAzumaya K (QAlg (L.prod:K) t) := by
  have n := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h.nonzero : (L.prod:K) ≠ 0)
  have k : IsUnit (2:K) := isUnit_iff_ne_zero.mpr (by norm_num)
  rcases Nat.even_or_odd L.length with e|e
  · exact ⟨2,by simp [Parameters,evenResidue h e],quaternion_azumaya k n k⟩
  rw [oddMode h e,special] at p
  obtain ⟨t,ht⟩ := atlas_exists (RingHom.id K) (fun _ => isUnit_iff_ne_zero.symm) k n p nz
  exact ⟨t,by simpa [Parameters,mod_eight h e] using ht,atlas_azumaya k n ht⟩

theorem exactValue (h : Factors L) (nd : L.Nodup) {u v x y z t : ℚ_[p]}
    (pt : Equations (mode L.prod) (L.prod:ℚ_[p]) 1 0 u v x y z)
    (nz : Nonzero u v x y z) (ht : Parameters L.prod u v x y z t) :
    invariant (L.prod:ℚ_[p]) t = if p ∈ L then 1/2 else 0 := by
  unfold invariant
  rcases Nat.even_or_odd L.length with e|o
  · simp [Parameters,evenResidue h e] at ht
    subst t
    by_cases g : p ∈ L <;> simp [constantSplit h nd e,g]
  rw [oddMode h o,special] at pt
  simp only [Parameters,mod_eight h o,↓reduceIte] at ht
  by_cases g : p ∈ L <;> simp [atlas_split_iff h nd pt nz ht,g]

theorem realValue (h : Factors L) {u v x y z t : ℝ} (ht : Parameters L.prod u v x y z t) :
    invariant (L.prod:ℝ) t = 0 := by
  have nm : (L.prod:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.nonzero
  have sq : IsSquare (L.prod:ℝ) := ⟨Real.sqrt L.prod,by rw [← sq,Real.sq_sqrt (Nat.cast_nonneg L.prod)]⟩
  unfold invariant
  apply ite_eq_left
  unfold Parameters at ht
  split at ht
  · exact atlas_split nm sq ht
  · subst t
    exact ⟨splitQuaternion (Real.sqrt _) nm (Real.sq_sqrt (Nat.cast_nonneg L.prod)).symm (by norm_num)⟩

end Family
end TranscendentalK3AndEtaleBrauerObstructions
