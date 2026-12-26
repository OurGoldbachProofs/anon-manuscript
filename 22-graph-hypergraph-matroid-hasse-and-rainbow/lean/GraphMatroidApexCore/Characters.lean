import GraphMatroidApexCore.Common

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

universe u
theorem characters {E : Type u} [Group E] [Finite E] (π : Q →* E) (sur : Surjective π)
    (comm : IsMulCommutative E) (exp : ∀ x : E, x^p = 1) :
    ∃ (B : Type u) (_ : AddCommGroup B) (_ : Finite B), Nat.card B = Nat.card E ∧
      Nonempty (Characters p Q B) := by
  let _ : CommGroup E := { ‹Group E› with mul_comm := comm.is_comm.comm }
  let _ : Module K (Additive E) := AddCommGroup.zmodModule (n:=p)
    (fun x => congrArg Additive.ofMul (exp x.toMul))
  let B := Additive E →ₗ[K] K
  let _ : Finite B := Finite.of_injective (fun g : B => (g : Additive E → K))
    (fun _ _ h => LinearMap.ext (congrFun h))
  refine ⟨B,inferInstance,inferInstance,?_,⟨⟨fun l x => l (Additive.ofMul (π x)),fun _ _ _ => rfl,
    ?_,?_⟩⟩⟩
  · change Nat.card (Additive E →ₗ[K] K) = Nat.card (Additive E)
    rw [Module.natCard_eq_pow_finrank («K» := K),Module.natCard_eq_pow_finrank («K» := K) (V:=Additive E),
      Module.finrank_linearMap,Module.finrank_self,mul_one]
  · intro l x y
    rw [map_mul]
    exact map_add l _ _
  · intro l h
    apply LinearMap.ext
    intro x
    obtain ⟨a,ha⟩ := sur x.toMul
    exact (congrArg l (congrArg Additive.ofMul ha.symm)).trans (h a)

theorem expCenter {E : Type*} [Group E] (m : Nat.card (E ⧸ center E) = p^2)
    (nc : ¬IsMulCommutative E) (x : E ⧸ center E) : x^p = 1 := by
  let _ := Nat.finite_of_card_ne_zero (show Nat.card (E ⧸ center E) ≠ 0 by rw [m]; exact pow_ne_zero _ (NeZero.ne p))
  obtain ⟨k,hk,t⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    ((orderOf_dvd_natCard x).trans (dvd_of_eq m))
  by_cases he : k = 2
  · have := isCyclic_of_orderOf_eq_card x (by rw [m,t,he])
    exact (nc (isMulCommutative_of_isCyclic_quotient_center_self E)).elim
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [t]
  simpa using pow_dvd_pow p (show k ≤ 1 by omega)

theorem noncommutativeBase [Finite G] [Finite Q] (hp : 3 ≤ p) (C : Cover p G Q)
    (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q) : p^9 ∣ Total G := by
  have hq := (centerThree n nc).2
  obtain ⟨A,_,_,sz,⟨D⟩⟩ := characters (QuotientGroup.mk' (center Q))
    (QuotientGroup.mk'_surjective _) (IsPGroup.isMulCommutative_of_card_eq_prime_sq hq) (expCenter hq nc)
  rw [hq] at sz
  apply regular hp n C
  intro S f hf hr
  rw [bundleSize]
  have e := orbitSize S
  rw [n,← pow_mul] at e
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (show Nat.card (O S) ∣ p^9 from ⟨_,e.symm⟩)
  rw [hk]
  by_cases h : 5 ≤ k
  · let B : Classes S Unit := ⟨fun _ => (),fun _ => (),fun _ => ⟨1,rfl⟩,fun _ _ _ => rfl⟩
    have q := extra hp n f hf D B 2 1 sz (by simp)
    rw [show p^9=p^5*p^(1+2+1) by ring]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ h) q
  have big : p^4 < Nat.card (St S) := by
    by_contra! he
    have t := Nat.mul_le_mul (show Nat.card (O S) ≤ p^4 by
      rw [hk]; exact Nat.pow_le_pow_right (NeZero.pos p) (by omega)) he
    rw [e,← pow_add] at t
    exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by decide : 4+4 < 3*3)).not_ge t
  obtain ⟨t,ht,⟨B⟩⟩ := common n nc hr big f
  have hne : centralizer ({t} : Set Q) ≠ ⊤ := by
    intro hh
    exact ht (mem_center_iff.mpr fun x => mem_centralizer_singleton_iff.mp
      (show x ∈ centralizer ({t} : Set Q) by rw [hh]; trivial))
  have hm : 3 ≤ Nat.card (Q ⧸ centralizer {t}) := by
    apply hp.trans
    apply le_of_mul_le_mul_right _ (pow_pos (NeZero.pos p) 2)
    rw [← pow_succ',← n]
    nth_rw 1 [(centralizer ({t} : Set Q)).card_eq_card_quotient_mul_card_subgroup]
    exact Nat.mul_le_mul_left _ (properBound n _ hne)
  have ub := orbitLower hr
  rw [n,hk] at ub
  rw [show p^9=p^3*p^(1+2+3) by ring]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp ub))
    (extra hp n f hf D B 2 3 sz hm)

end
end GraphMatroidApex
