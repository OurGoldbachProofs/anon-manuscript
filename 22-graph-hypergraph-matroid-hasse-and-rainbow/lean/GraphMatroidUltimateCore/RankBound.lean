import GraphMatroidUltimateCore.RankCount

namespace GraphMatroidUltimate
open GraphMatroidApex Function Subgroup
noncomputable section

variable {p n a b : ℕ}

theorem rankGrowth (hp : 3 ≤ p) (hn : 3 ≤ n) (step : 5 ≤ p ∨ 4 ≤ n)
    (ha : a ≤ n) :
    2 * (2*n+a-1) ≤ p^(n-1) ∧ (2*n+a-1) * p ≤ 2 * p^(n-1) := by
  have bounds : 2*(2*n+a-1) ≤ p^(n-2)*p ∧ 2*n+a-1 ≤ 2*p^(n-2) := by
    by_cases h : n=3
    · subst n
      have five : 5 ≤ p := by omega
      have s := Nat.mul_le_mul five five
      rw [show 3-2=1 by decide,pow_one]
      omega
    have k : 4 ≤ n := by omega
    have exp (m : ℕ) (hm : 4 ≤ m) : 2*m ≤ p^(m-2) := by
      induction m, hm using Nat.le_induction with
      | base => exact le_trans (by decide : 2*4 ≤ 3^(4-2)) (Nat.pow_le_pow_left hp _)
      | succ m hm ih =>
        rw [show m+1-2 = m-2+1 by omega,pow_succ]
        have := Nat.mul_le_mul ih hp
        omega
    have big := exp n k
    have := Nat.mul_le_mul big hp
    omega
  rw [show n-1 = n-2+1 by omega,pow_succ,← mul_assoc]
  exact ⟨bounds.1,Nat.mul_le_mul_right _ bounds.2⟩

variable {G : Type*} [CommGroup G]

theorem rankSmall [Finite G] (H : Subgroup G) [IsCyclic H]
    (z : H) (hz : orderOf z = p) (x : G) (hx : x ∈ H) (he : x^p=1) :
    x ∈ zpowers z.val := by
  let K := (powMonoidHom p : H →* H).ker
  have hd : p ∣ Nat.card H := hz ▸ _root_.orderOf_dvd_natCard z
  have size : Nat.card K = p := (IsCyclic.card_powMonoidHom_ker H p).trans (Nat.gcd_eq_right hd)
  have e : zpowers z = K := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr ?_) ?_
    · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz)
    · rw [size,Nat.card_zpowers,hz]
  have h : (⟨x,hx⟩ : H) ∈ K := Subtype.ext (by
    change ((⟨x,hx⟩ : H)^p).val = (1 : H).val
    simpa using he)
  rw [← e] at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by simpa using congrArg Subtype.val hi⟩

variable [Fact p.Prime]

/-- A lower bound at every rank, in terms of the group exponent. -/
theorem abelianExponent (hp : 3 ≤ p) (hn : 3 ≤ n) (step : 5 ≤ p ∨ 4 ≤ n)
    (ng : Nat.card G = p^n) (eg : Monoid.exponent G = p^a) :
    p^(2*n+a-1) ∣ Total G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [ng]; exact pow_ne_zero n (NeZero.ne p))
  obtain ⟨u,hu⟩ := Monoid.exists_orderOf_eq_exponent (G:=G)
    ⟨Nat.card G,Nat.card_pos,fun _ => pow_card_eq_one'⟩
  let H := zpowers u
  have nh : Nat.card H = p^a := (Nat.card_zpowers u).trans (hu.trans eg)
  have ha : a ≤ n := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp
    (by rw [← nh,← ng]; exact H.card_subgroup_dvd_card)
  have hd : p ∣ Nat.card H := by
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=G) p (by
      rw [ng]; exact dvd_pow_self _ (by omega))
    rw [nh,← eg,← hx]
    exact Monoid.order_dvd_exponent x
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=H) p hd
  have h : orderOf z.val = p := (orderOf_coe z).trans hz
  obtain ⟨C,hC⟩ := zline z.val h (mem_center_iff.mpr (fun _ => mul_comm _ _))
  have t : RankTower C H := by
    refine ⟨IsPGroup.of_card ng,fun x hx he => ?_⟩
    rw [hC]
    exact (QuotientGroup.eq_one_iff x).mpr (rankSmall H z hz x hx he)
  have nq : Nat.card (G ⧸ zpowers z.val) = p^(n-1) := by
    have eq := (zpowers z.val).card_eq_card_quotient_mul_card_subgroup
    rw [ng,Nat.card_zpowers,h] at eq
    apply mul_right_cancel₀ (NeZero.ne p)
    rw [← eq,← pow_succ,Nat.sub_add_cancel (by omega)]
  obtain ⟨small,wide⟩ := rankGrowth hp hn step ha
  rw [← nq] at small wide
  apply rankCount t hp small wide
  have d : Monoid.exponent (G ⧸ zpowers z.val) ∣ Nat.card H :=
    (Group.exponent_quotient_dvd _).trans (dvd_of_eq (eg.trans nh.symm))
  rw [rankSize t,rankDualCard _ _ d,nq,nh,ng,← pow_add,← pow_add]
  congr 1
  omega

/-- The product of the cyclic groups of orders p^a and p^b, allowing the second factor to be trivial. -/
theorem rankTwoAbelian (hp : 3 ≤ p) (hab : b ≤ a) (hn : 3 ≤ a+b)
    (step : 5 ≤ p ∨ 4 ≤ a+b) :
    p^(2*(a+b)+a-1) ∣ Total (Multiplicative (ZMod (p^a)) × Multiplicative (ZMod (p^b))) := by
  have card (k : ℕ) : Nat.card (Multiplicative (ZMod (p^k))) = p^k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  apply abelianExponent hp hn step
  · rw [Nat.card_prod,card a,card b,pow_add]
  · rw [Monoid.exponent_prod,IsCyclic.exponent_eq_card,IsCyclic.exponent_eq_card,
      card a,card b]
    exact Nat.lcm_eq_left (pow_dvd_pow p hab)

end
end GraphMatroidUltimate
