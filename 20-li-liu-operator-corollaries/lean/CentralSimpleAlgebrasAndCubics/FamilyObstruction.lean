import CentralSimpleAlgebrasAndCubics.FamilyRamified
import CentralSimpleAlgebrasAndCubics.PowerWindows
import CentralSimpleAlgebrasAndCubics.ProjectiveSymbols
import CentralSimpleAlgebrasAndCubics.DyadicCubes
import CentralSimpleAlgebrasAndCubics.CyclicPeriod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Eisen Cyclic Window

variable {L : List ℕ} {p k : ℕ}

theorem family_smooth {F : Type*} [Field F] [CharZero F] (h : Places L) {x y z t : F}
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    3*x^2 ≠ 0 ∨ 3*(L.prod^2:ℕ)*y^2 ≠ 0 ∨ 3*(rad L)*z^2 ≠ 0 ∨
      3*((2^(L.length%3))^2:ℕ)*t^2 ≠ 0 := by
  have hp := product_pos h
  have hM : ((L.prod^2:ℕ):F) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hD : ((rad L):F) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold rad; positivity)
  have hb : (((2^(L.length%3))^2:ℕ):F) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  simpa only [mul_one] using smooth (by exact one_ne_zero : (1:F) ≠ 0) hM hD hb hn

theorem matched_companion (L : List ℕ) :
    Soluble (1:ℚ) (L.prod^2:ℕ) (rad L) 1 :=
  ⟨1,0,0,-1,by norm_num,by simp⟩

theorem family_period_three [Fact p.Prime] (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) :
    ∃ ω : ℤ_[p], PadicInt.toZMod ω = ρ w ∧ IsPrimitiveRoot (ω:ℚ_[p]) 3 ∧
    ∀ P : FamilyPoint L p, ∃ A : CSA.{0,0} ℚ_[p],
      Nonempty (A ≃ₐ[ℚ_[p]] Symbol (rad L:ℚ_[p]) (familyFirst P ω) ω) ∧
      HasPeriod A 3 ∧ HasIndex (br A) 3 := by
  obtain ⟨ω,hω,hw,ns⟩ := family_nonsplit_branches h hn hk hp ρ
  refine ⟨ω,hω,hw,fun P => ?_⟩
  have hM := product_pos h
  have ha : (rad L:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold rad; positivity)
  have hb : (↑(ramifiedValue ω P):ℚ_[p]) ≠ 0 := by
    apply PadicInt.coe_ne_zero.mpr
    intro e
    have h' := ramified_residue ρ hω P
    rw [e,map_zero] at h'
    exact (family_symbol h hn hk hp ρ P).1 h'.symm
  exact ⟨symbolCSA ha hb hw,⟨AlgEquiv.refl⟩,period_index_three ha hb hw (ns P)⟩

def Obstructed (L : List ℕ) : Prop :=
  Family ℝ L ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Family ℚ_[p] L) ∧ ¬Family ℚ L ∧
  Nonempty (FamilyAdeles L) ∧ (∃ a : ℚ_[3], a^3=(rad L:ℚ_[3])) ∧
  ∃ h : Places L, ∀ P : FamilyAdeles L,
    Window.fraction 3 (familyLocalSum h P) = ↑((L.length:ℚ)/3) ∧
    Window.fraction 3 (familyLocalSum h P) ≠ 0 ∧
    (∃ c : LocalE 2, c^3=familyDyadic (P 2)) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ∉ L →
      Harmless (rad L) (familyFirst (P p)) (familySecond (P p))) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∀ hp : p ∈ L, branchTotal (h p hp).2.1 (P p)=1 ∧
      ∀ ρ : E →+* ZMod p, ∃ ω : ℤ_[p], PadicInt.toZMod ω=ρ w ∧
        IsPrimitiveRoot (ω:ℚ_[p]) 3 ∧ ∃ A : CSA.{0,0} ℚ_[p],
        Nonempty (A ≃ₐ[ℚ_[p]] Symbol (rad L:ℚ_[p]) (familyFirst (P p) ω) ω) ∧
        HasPeriod A 3 ∧ HasIndex (br A) 3)

theorem family_obstruction (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length) :
    Obstructed L := by
  obtain ⟨hr,hp,hq⟩ := family_wall h hn hk
  obtain ⟨ha,h3,ht⟩ := familyLocalSum_nonvacuous h hn hk
  refine ⟨hr,hp,hq,ha,h3,h,fun P =>
    ⟨(ht P).1,(ht P).2,family_cube_two h hk (P 2),
      fun q _ h2 hh hout => family_good h hk hh h2 hout (P q),?_⟩⟩
  intro q hq' hm
  refine ⟨branchTotal_eq h hn hk hm (P q), fun ρ => ?_⟩
  obtain ⟨ω,hω,hw,he⟩ := family_period_three h hn hk hm ρ
  exact ⟨ω,hω,hw,he (P q)⟩

theorem concrete_obstructions (hk : k ≤ 5) (h3 : ¬3 ∣ k) :
    Obstructed (smallPrimes.take k) ∧ Obstructed (largePrimes.take k) := by
  obtain ⟨hs,ns,ls,_⟩ := small_certificates hk
  obtain ⟨hb,nb,lb,_⟩ := large_certificates hk
  exact ⟨family_obstruction hs ns (by rwa [ls]),family_obstruction hb nb (by rwa [lb])⟩

theorem obstruction_window {X H : ℕ} (room : Room k 18 6 X H) (h : CubicERH X H)
    (hk : ¬3 ∣ k) :
    ∃ L : List ℕ, L.Nodup ∧ L.length=k ∧
      (∀ q ∈ L, X<q ∧ q≤X+H) ∧ Places L ∧ Obstructed L := by
  obtain ⟨L,hn,hl,hL,hp,_⟩ := short_window room h
  exact ⟨L,hn,hl,hL,hp,family_obstruction hp hn (by rwa [hl])⟩

end Cubic
end CentralSimpleAlgebrasAndCubics
