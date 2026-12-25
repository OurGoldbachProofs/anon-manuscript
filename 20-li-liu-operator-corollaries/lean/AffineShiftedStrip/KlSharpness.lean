import AffineShiftedStrip.KlLifting
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


noncomputable section

variable {R : Type} [CommRing R] [Fintype R]
variable {C : Chain R} (P : Uniformizer C)

include P
theorem cubeVanish (d : R) (hd : C.e ≤ 3*C.v d) : d^3 = 0 :=
  (P.detects _).mp (by rw [pow_succ,sq,C.mul,C.mul]; omega)

theorem cubeIdeal (x y : R) (hx : C.e ≤ 3*C.v x) (hy : C.e ≤ 3*C.v y) :
    x^2*y = 0 ∧ x*y^2 = 0 :=
  ⟨(P.detects _).mp (by rw [sq,C.mul,C.mul]; omega),
   (P.detects _).mp (by rw [sq,C.mul,C.mul]; omega)⟩

variable [CharP R 2]

theorem stationaryOne (ψ : AddChar R ℂ) (hsq : ∀ z, ψ (z^2) = 1)
    (x : R) (k : ℕ) (hk : C.e = 3*k) (hx : k ≤ C.v (x-1)) :
    survives P ψ 1 1 x k := by
  intro y
  have hy : k ≤ C.v (P.π^k*y) := by rw [C.mul,uniformizerPower]; omega
  have ht := cubeIdeal P (x-1) (P.π^k*y) (by omega) (by omega)
  have h : phase 1 1 x (P.π^k*y) = (P.π^k*y)^2 := by
    unfold phase
    linear_combination - ht.1 + (x^2+x+1)*ht.2 + ((P.π^k*y)*(1-x)) * (CharTwo.two_eq_zero (R:=R))
  rw [h,hsq]

theorem stationaryValue (ψ : AddChar R ℂ) (hsq : ∀ z, ψ (z^2) = 1)
    (u : Rˣ) (k : ℕ) (hk : C.e = 3*k) (hx : k ≤ C.v ((↑(u⁻¹):R)-1)) :
    ψ (↑u + (↑(u⁻¹):R)) = 1 := by
  let d := (↑(u⁻¹):R)-1
  have hd : d^3 = 0 := cubeVanish P d (by unfold d; omega)
  have he : (↑u + (↑(u⁻¹):R)) = d^2 := by
    unfold d at *
    linear_combination -↑u * hd + ((↑(u⁻¹):R)^2 - 3*↑(u⁻¹) + 3) * u.mul_inv +
      CharTwo.two_eq_zero (R:=R)
  rw [he,hsq]

variable [DecidableEq R]
open scoped Classical

theorem stationarySet (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (hsq : ∀ z, ψ (z^2) = 1)
    (k : ℕ) (hk : C.e = 3*k) (u : Rˣ) :
    u ∈ active P ψ 1 1 k ↔ k ≤ C.v ((↑(u⁻¹):R)-1) := by
  rw [active,mem_filter, and_iff_right (mem_univ _)]
  refine ⟨fun hu => ?_, stationaryOne P ψ hsq _ k hk⟩
  have h1 : survives P ψ 1 1 1 k := stationaryOne P ψ hsq 1 k hk (by rw [sub_self,C.zero]; omega)
  have h := classCongruence P ψ hψ 1 1 _ 1 ((P.unit _).mpr isUnit_one)
    k (by omega) hu h1
  omega

/-- Sharpness for the top-bit character of a binary truncated polynomial ring.
Its only extra requirement is that it annihilate every square. -/
theorem sharp (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (hsq : ∀ z, ψ (z^2) = 1)
    (m : ℕ) (he : C.e = 6*m) (hq : C.q = 2) :
    kl ψ 1 1 = (2:ℂ)^(4*m) := by
  let S := active P ψ 1 1 (2*m)
  have hset := stationarySet P ψ hψ hsq (2*m) (by omega)
  have hcard : #S = #({x : R | 2*m ≤ C.v x} : Finset R) := by
    refine card_bij (fun u _ => (↑(u⁻¹):R)-1) ?_ ?_ ?_
    · exact fun u hu => mem_filter.mpr ⟨mem_univ _,(hset u).mp hu⟩
    · exact fun u _ v _ h => inv_injective (Units.ext (sub_left_inj.mp h))
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      have hz := cubeVanish P x (by omega)
      let v := shift x hz 1
      have hv : (↑v : R) = 1+x := rfl
      have hp : (↑((v⁻¹)⁻¹):R)-1 = x := by rw [inv_inv,hv,add_sub_cancel_left]
      exact ⟨v⁻¹,(hset _).mpr (hp.symm ▸ hx'),hp⟩
  rw [C.count _ (by omega),hq,he,show 6*m-2*m = 4*m by omega] at hcard
  have hval (u : Rˣ) (hu : u ∈ S) : ψ (1*↑u+1*↑(u⁻¹)) = 1 := by
    rw [one_mul,one_mul]
    exact stationaryValue P ψ hsq u (2*m) (by omega) ((hset u).mp hu)
  rw [localized P ψ 1 1 (2*m) (by omega)]
  change ∑ u ∈ S, ψ _ = _
  rw [sum_congr rfl hval, sum_const,hcard,nsmul_eq_mul,mul_one]
  norm_cast

end
end AffineShiftedStrip.Kloosterman
