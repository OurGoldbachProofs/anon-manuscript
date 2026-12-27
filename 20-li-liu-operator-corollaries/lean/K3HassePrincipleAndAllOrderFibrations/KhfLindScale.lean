import K3HassePrincipleAndAllOrderFibrations.KhfLindPrimes
import K3HassePrincipleAndAllOrderFibrations.KhfRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Lind

def Scale (p c : ℕ) : Prop :=
  c.Prime ∧ c % p = 1 ∧ c%4=3 ∧
  ((c:ZMod 256)^4=p+32 ∨ (c:ZMod 64)^4=p+8)

set_option maxHeartbeats 3000000 in
theorem scaleTable : ∀ p : Fin 256, p.val%8=1 → ∃ t : Fin 64, t.val%4=3 ∧
    ((t.val:ZMod 256)^4=p.val+32 ∨ (t.val:ZMod 64)^4=p.val+8) := by decide +kernel

theorem scales {p : ℕ} [Fact p.Prime] (h : p%8=1) (B : ℕ) : ∃ c > B, Scale p c := by
  have hp := (Fact.out : p.Prime)
  have h2 := hp.two_le
  obtain ⟨t,ht,he⟩ := scaleTable ⟨p%256,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  dsimp only at he
  have co : Nat.Coprime 256 p := by
    rw [show 256=2^8 by decide]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left _
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder co t.val 1
  have cu : u.Coprime (256*p) := by
    have cu1 : u.Coprime 256 := by
      rw [show 256=2^8 by decide]
      exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by unfold Nat.ModEq at hu; omega))).pow_right _
    have cu2 : u.Coprime p := hp.coprime_iff_not_dvd.mpr (by
      rw [Nat.dvd_iff_mod_eq_zero]
      unfold Nat.ModEq at hv
      rw [Nat.mod_eq_of_lt hp.one_lt] at hv
      omega) |>.symm
    exact cu1.mul_right cu2
  obtain ⟨c,gt,pr,e⟩ := Nat.forall_exists_prime_gt_and_modEq B (by positivity) cu
  have ec := (e.of_dvd (dvd_mul_right 256 p)).trans hu
  have cp := (e.of_dvd (dvd_mul_left p 256)).trans hv
  unfold Nat.ModEq at cp
  rw [Nat.mod_eq_of_lt hp.one_lt] at cp
  refine ⟨c,gt,pr,cp,by unfold Nat.ModEq at ec; omega,?_⟩
  rcases he with l|r
  · left
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr ec,l,ZMod.natCast_mod]
  right
  have d : p%256 ≡ p [MOD 64] := by unfold Nat.ModEq; omega
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr (ec.of_dvd (by decide : 64 ∣ 256)),r,
    (ZMod.natCast_eq_natCast_iff ..).mpr d]

theorem binaryLift {c p : ℕ} (h : (c:ZMod 256)^4=p+32 ∨ (c:ZMod 64)^4=p+8) :
    ∃ y : ℚ_[2], 2*y^2=(c:ℚ_[2])^4-p := by
  have go (a s : ℤ) (e : (c:ℤ)^4-p=2*s^2*(1+8*a)) :
      ∃ y : ℚ_[2], 2*y^2=(c:ℚ_[2])^4-p := by
    obtain ⟨z,hz⟩ := Ternary.dyadic_one (x := 1+8*a) (by
      rw [map_add,map_one,map_mul,map_ofNat,show (8:ZMod (2^3))=0 by decide +kernel,zero_mul,add_zero])
    have zq : (z:ℚ_[2])^2=1+8*a := by
      simpa only [← PadicInt.Coe.ringHom_apply,map_pow,map_add,map_one,map_mul,map_ofNat,
        map_intCast] using congrArg PadicInt.Coe.ringHom hz
    refine ⟨s*z,?_⟩
    rw [mul_pow,zq,← mul_assoc,eq_comm]
    exact_mod_cast e
  rcases h with h|h
  · have d : (256:ℤ) ∣ (c:ℤ)^4-p-32 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 256).mp
      push_cast; rw [h]; ring
    obtain ⟨a,e⟩ := d
    exact go a 4 (by linear_combination e)
  have d : (64:ℤ) ∣ (c:ℤ)^4-p-8 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mp
    push_cast; rw [h]; ring
  obtain ⟨a,e⟩ := d
  exact go a 2 (by linear_combination e)

theorem atScale {p c : ℕ} [Fact p.Prime] (h : p%8=1) (hc : Scale p c) [Fact c.Prime] :
    IsSquare (2:ZMod c) ∨ IsSquare ((-2:ZMod c)*p) := by
  have hc4 := hc.2.2.1
  have n : c ≠ 2 := by omega
  by_cases ht : c%8=7
  · exact .inl ((ZMod.exists_sq_eq_two_iff n).mpr (.inr ht))
  right
  have hp : IsSquare (p:ZMod c) := by
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) n,
      ← ZMod.natCast_mod,hc.2.1,Nat.cast_one]
    exact IsSquare.one
  exact ((ZMod.exists_sq_eq_neg_two_iff n).mpr (.inr (by omega))).mul hp
end Lind

end K3HassePrincipleAndAllOrderFibrations
