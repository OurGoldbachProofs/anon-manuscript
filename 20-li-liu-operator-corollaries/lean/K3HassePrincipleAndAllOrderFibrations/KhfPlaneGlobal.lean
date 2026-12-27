import K3HassePrincipleAndAllOrderFibrations.KhfOddCharts
import K3HassePrincipleAndAllOrderFibrations.KhfComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
open Hilbert Descent

set_option maxHeartbeats 3000000 in
theorem scale {K : Type*} [CommRing K] (d x y z : K) :
    form (d*x) (d*y) (d*z) = (d^3)^2*form x y z := by
  unfold form
  ring

theorem integral (h : Soluble ℚ) :
    ∃ x y z w : ℤ, Primitive x y z ∧ w^2=form x y z := by
  obtain ⟨x,y,z,w,n,e⟩ := h
  obtain ⟨d,a,b,c,hd,hx,hy,hz⟩ := clearThree x y z
  have q : IsSquare (form a b c) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨d^3*w,?_⟩
    have t := scale d x y z
    rw [hx,hy,hz,← e] at t
    rw [← sq,mul_pow,← t]
    simp [form]
  obtain ⟨i,j,k,⟨u,eu⟩,np⟩ := normalize (fun r s t => IsSquare (form r s t))
    (fun v nv r s t h => square_scale (pow_ne_zero 3 nv) ((scale v r s t) ▸ h))
    ⟨a,b,c,q,by
      rintro ⟨rfl,rfl,rfl⟩
      simp [hd] at hx hy hz
      exact n ⟨hx,hy,hz⟩⟩
  exact ⟨i,j,k,u,np,by rw [sq,eu]⟩

theorem modFour {x y z w : ℤ} (np : Primitive x y z) (e : w^2=form x y z) :
    (↑(qa x y z):ZMod 4)=3 ∧ (↑(qb x y z):ZMod 4)=3 ∧ (↑(ab x y z):ZMod 4)=3 := by
  have even (a : ℤ) (h : 2*(a:ZMod 4)=0) : (2:ℤ) ∣ a := by
    have v : ((2*a:ℤ):ZMod 4)=0 := by push_cast; exact h
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v
    norm_num at u
    omega
  have nz : ¬(2*(x:ZMod 4)=0 ∧ 2*(y:ZMod 4)=0 ∧ 2*(z:ZMod 4)=0) :=
    fun h => np 2 Nat.prime_two ⟨even x h.1,even y h.2.1,even z h.2.2⟩
  rw [determinant] at e
  rw [minor_ab]
  have h := congrArg (Int.castRingHom (ZMod 4)) e
  have v := table (x:ZMod 4) y z w nz (by simpa [disc,qa,qb,qc,qd,qe,qf] using h)
  simpa [qa,qb,qd] using v

theorem dyadicSign {a d : ℤ} (ha : (a:ZMod 4)=3) (hd : (d:ZMod 4)=3)
    (na : a ≠ 0) (nd : d ≠ 0) : symbol 2 (ofZ a na) (ofZ d nd) = -1 := by
  have odd (x : ℤ) (h : (x:ZMod 4)=3) : (x:ZMod 2) ≠ 0 := by
    have t := congrArg (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) h
    rw [map_intCast,map_ofNat] at t
    rw [t]; decide +kernel
  obtain ⟨oa,ua⟩ := unitOrder (odd a ha) na
  obtain ⟨od,ud⟩ := unitOrder (odd d hd) nd
  have v : ZMod.χ₄ 3 = -1 := by decide +kernel
  rw [dyadic_formula,oa,od,pow_zero,pow_zero,mul_one,mul_one,pow_mul,epsilon_unit,
    ua,ha,v,epsilon_unit,ud,hd,v]

theorem empty : ¬Soluble ℚ := by
  intro h
  obtain ⟨x,y,z,w,np,e⟩ := integral h
  obtain ⟨a,b,d⟩ := modFour np e
  have nz {k : ℤ} (t : (k:ZMod 4)=3) : k ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at t
    exact (by decide +kernel : (0:ZMod 4) ≠ 3) t
  let A := ofZ _ (nz a)
  let D := ofZ _ (nz d)
  have v := reciprocity_union A D
  rw [Finset.prod_eq_single 2] at v
  · have t : symbol 2 A D = -1 := dyadicSign a d (nz a) (nz d)
    omega
  · intro p hp h2
    have place : p=0 ∨ p.Prime :=
      (Finset.mem_union.mp hp).elim (place_valid _ A) (place_valid _ D)
    rcases place with rfl|pr
    · have u : (0:ℚ) ≤ A := by
        change (0:ℚ) ≤ (qa x y z:ℤ)
        exact_mod_cast (show 0 ≤ qa x y z by unfold qa; positivity)
      rw [real_formula,ite_eq_right (fun t => (not_lt.mpr u) t.1)]
    have : Fact p.Prime := ⟨pr⟩
    exact oddChart h2 (by simpa only [Base,ZMod.intCast_zmod_eq_zero_iff_dvd] using np p pr)
      e (nz a) (nz b) (nz d)
  · simp [places]

theorem hasse : Soluble ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Soluble ℚ_[p]) ∧ ¬Soluble ℚ :=
  ⟨real,finite,empty⟩

abbrev Representative (K : Type) [Field K] :=
  {v : Fin 4 → K // Base (v 0) (v 1) (v 2) ∧ v 3 ^ 2 = form (v 0) (v 1) (v 2)}

structure Adeles where
  realPoint : Representative ℝ
  finitePoint : ∀ p : ℕ, ∀ [Fact p.Prime], Representative ℚ_[p]

theorem represent {K : Type} [Field K] (h : Soluble K) : Nonempty (Representative K) := by
  obtain ⟨x,y,z,w,b,e⟩ := h
  exact ⟨⟨![x,y,z,w],b,e⟩⟩

theorem adeles : Nonempty Adeles :=
  ⟨⟨Classical.choice (represent real),fun p _ => Classical.choice (represent (finite p))⟩⟩

theorem algebraic {B : Type} [AddCommGroup B] (G : Comparison.Picard Adeles B) (hr : G.rho=1) :
    ¬Soluble ℚ ∧ ∃ P : Adeles, ∀ b ∈ G.algebraic, Comparison.total (G.evaluation b P)=0 := by
  obtain ⟨P⟩ := adeles
  refine ⟨empty,P,?_⟩
  intro b hb
  obtain ⟨v,rfl⟩ := G.rankOne hr b hb
  rw [G.pullback,Comparison.constantSum]
end Sextic

end K3HassePrincipleAndAllOrderFibrations
