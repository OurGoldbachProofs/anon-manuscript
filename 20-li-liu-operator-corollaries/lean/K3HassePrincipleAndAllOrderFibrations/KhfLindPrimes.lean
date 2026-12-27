import K3HassePrincipleAndAllOrderFibrations.KhfLindDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Lind

theorem eighth {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (e : (n:ZMod p)^4 = -1) : p % 8 = 1 := by
  have n2 : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 hp
  have hn : (n:ZMod p) ≠ 0 := fun z => by simp [z] at e
  have ho : orderOf (n:ZMod p) = 8 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · change (n:ZMod p)^4 ≠ 1
      rw [e]
      exact fun h => n2 (by linear_combination -h)
    change (n:ZMod p)^(4*2) = 1
    rw [pow_mul,e]; norm_num
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [ho] at hd
  have := (Fact.out : p.Prime).two_le
  omega

theorem construct {m : ℕ} (hm : Odd m) :
    ∃ p, p.Prime ∧ p ∣ (2*m^2)^4+1 ∧ Exceptional p := by
  let n := 2*m^2
  have he : Even n := even_two.mul_right _
  have ha : (n^2+1)%8=5 := by
    obtain ⟨j,hj⟩ := hm
    have e : n^2+1=8*(8*j^4+16*j^3+12*j^2+4*j)+5 := by unfold n; rw [hj]; ring
    omega
  have hb : Odd (n^4+1) := by
    rw [Nat.odd_iff]
    have h := Nat.even_iff.mp (he.pow_of_ne_zero (by decide : 4 ≠ 0))
    omega
  have r : jacobiSym ((n^2+1:ℕ):ℤ) (n^4+1) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hb]
    have e : ((n^4+1:ℕ):ℤ) % (↑(n^2+1:ℕ):ℤ) = 2 % (↑(n^2+1:ℕ):ℤ) := by
      have eq : ((n^4+1:ℕ):ℤ) = 2 + ((n:ℤ)^2-1)*↑(n^2+1:ℕ) := by push_cast; ring
      rw [eq,Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left' e,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  obtain ⟨p,hp,d,u⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one r
  have h2 : p ≠ 2 := fun h => by rw [h] at d; exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr d)
  have : Fact p.Prime := ⟨hp⟩
  have D := (ZMod.natCast_eq_zero_iff ..).mpr d
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,add_eq_zero_iff_eq_neg] at D
  have hp8 := eighth h2 D
  refine ⟨p,hp,d,hp8,?_⟩
  have hn : (n:ZMod p) ≠ 0 := fun z => by simp [z] at D
  have sn : IsSquare (n:ZMod p) := by
    have h : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff h2).mpr (.inl hp8)
    simpa [n,sq] using h.mul (IsSquare.sq (m:ZMod p))
  have en := (ZMod.euler_criterion p hn).mp sn
  have v := legendreSym.eq_pow p ((n^2+1:ℕ):ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym,u] at v
  push_cast at v
  have heq : ((n:ZMod p)^2+1)^2=2*(n:ZMod p)^2 := by linear_combination D
  have k := hp.two_le
  rw [show p/2 = 2*((p-1)/4) by omega,pow_mul,heq,mul_pow,← pow_mul,
    show 2*((p-1)/4)=p/2 by omega,en,mul_one] at v
  exact v.symm

theorem unbounded (B : ℕ) : ∃ p > B, p.Prime ∧ Exceptional p := by
  let s := (Finset.range (B+1)).filter Odd
  let m := ∏ j ∈ s, j
  have oddProd (t : Finset ℕ) (h : ∀ j ∈ t, Odd j) : Odd (∏ j ∈ t, j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ht ih =>
      rw [Finset.prod_insert ht]
      exact (h a (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  have hm : Odd m := oddProd s (fun j hj => (Finset.mem_filter.mp hj).2)
  obtain ⟨p,hp,d,v⟩ := construct hm
  refine ⟨p,?_,hp,v⟩
  by_contra! le
  have h8 := v.1
  have mem : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.odd_iff.mpr (by omega)⟩
  have pd : p ∣ m := Finset.dvd_prod_of_mem (fun i : ℕ => i) mem
  have q : p ∣ 1 := (Nat.dvd_add_right (dvd_pow (dvd_mul_of_dvd_right
    (dvd_pow pd (by decide : 2 ≠ 0)) 2) (by decide : 4 ≠ 0))).mp d
  exact hp.not_dvd_one q
end Lind

end K3HassePrincipleAndAllOrderFibrations
