import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyPadicValues
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenCharacterJacobi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

variable {p : ℕ} [Fact p.Prime] {L : List ℕ}

omit [Fact p.Prime] in
theorem rad_simple (h : Places L) (hn : L.Nodup) (hp : p ∈ L) :
    ∃ b : ℤ, (rad L:ℤ) = (p:ℤ)*b ∧ ¬(p:ℤ) ∣ b := by
  obtain ⟨m,em,hm⟩ := list_split h hn hp
  have pr := (h p hp).1
  have h2 : ¬(p:ℤ) ∣ 2 := by
    intro hd
    have h' := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast hd)
    have h9 := (h p hp).2.1
    omega
  have qp := Nat.prime_iff_prime_int.mp pr
  refine ⟨m*2^(L.length%3),?_,fun e => (qp.dvd_or_dvd e).elim hm fun f =>
    h2 (qp.dvd_of_dvd_pow f)⟩
  rw [rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,em,mul_assoc]

theorem branch_ext {ρ σ : E →+* ZMod p} (hw : ρ w = σ w) : ρ = σ := by
  apply RingHom.ext
  intro z
  rw [asPair z]
  simp only [map_add, map_mul, map_intCast, hw]

/-- Enumerate all residue maps at a split rational prime. -/
theorem split_branches (hp : p % 9 = 4) :
    ∃ s : Finset (E →+* ZMod p), s.card = 2 ∧ ∀ τ, τ ∈ s := by
  classical
  obtain ⟨χ,hχ,h3⟩ := existsCubic p (by omega)
  obtain ⟨ρ,_⟩ := Eisen.residue (normJacobi hχ h3)
  have hr := root_prim (by omega : p ≠ 3) ρ
  have hw (τ : E →+* ZMod p) : τ w ^ 2 + τ w + 1 = 0 := by
    simpa only [map_pow,map_add,map_one,map_zero] using congrArg τ w_sq
  have H : ((ρ w)^2)^2+(ρ w)^2+1=0 := by
    rw [← pow_mul, show 2*2=3+1 from rfl, pow_succ,hr.pow_eq_one,one_mul,add_comm (ρ w)]
    exact hw ρ
  let σ := evalRoot ((ρ w)^2) H
  have hs : σ w = (ρ w)^2 := eval_root _ _
  have hne : ρ ≠ σ := by
    intro e
    have he : (ρ w)^1=(ρ w)^2 := by rw [pow_one, ← hs, e]
    exact (by decide : (1:ℕ) ≠ 2) (hr.pow_inj (by decide) (by decide) he)
  refine ⟨{ρ,σ}, by simp [hne], fun τ => ?_⟩
  have he : (τ w-ρ w)*(τ w-(ρ w)^2)=0 := by
    linear_combination hw τ - (τ w)*hw ρ + hr.pow_eq_one
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (branch_ext (sub_eq_zero.mp h))
  exact Or.inr (branch_ext ((sub_eq_zero.mp h).trans hs.symm))

/-- Negative exponent of a cubic residue symbol relative to the specified root. -/
def inverseThird {K : Type*} [Field K] (r s : K) : ZMod 3 := by
  classical
  exact if s = 1 then 0 else if s = r then 2 else 1

theorem inverseThird_spec {K : Type*} [Field K] {r s : K}
    (hr : IsPrimitiveRoot r 3) (hs : s^3 = 1) : r^(inverseThird r s).val * s = 1 := by
  obtain ⟨i,hi,he⟩ := hr.eq_pow_of_pow_eq_one hs
  subst s
  have h1 := hr.ne_one (by decide)
  have h2 : r^2 ≠ 1 := fun e => (by decide : (2:ℕ) ≠ 0)
    (hr.pow_inj (by decide) (by decide) (e.trans (pow_zero r).symm))
  have h3 : r^2 ≠ r := fun e => (by decide : (2:ℕ) ≠ 1)
    (hr.pow_inj (by decide) (by decide) (e.trans (pow_one r).symm))
  interval_cases i
  · simp [inverseThird]
  · rw [pow_one]
    simp only [inverseThird, ite_eq_right h1, ite_true]
    change r^2*r=1
    rw [← pow_succ]
    exact hr.pow_eq_one
  simp only [inverseThird, ite_eq_right h2, ite_eq_right h3]
  change r^1*r^2=1
  rw [← pow_add]
  exact hr.pow_eq_one

def tameAt (ρ : E →+* ZMod p) (P : FamilyPoint L p) : ZMod 3 :=
  inverseThird (ρ w) (splitResidue ρ P ^ ((p-1)/3))

theorem tameAt_eq (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) (P : FamilyPoint L p) : tameAt ρ P = 2 := by
  have h9 := (h p hp).2.1
  rw [tameAt, (family_symbol h hn hk hp ρ P).2]
  simp [inverseThird, (root_prim (by omega : p ≠ 3) ρ).ne_one (by decide)]

def branchTotal (hp : p % 9 = 4) (P : FamilyPoint L p) : ZMod 3 :=
  ∑ ρ ∈ (split_branches hp).choose, tameAt ρ P

theorem branchTotal_eq (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (P : FamilyPoint L p) : branchTotal (h p hp).2.1 P = 1 := by
  simp only [branchTotal, tameAt_eq h hn hk hp, Finset.sum_const,
    (split_branches (h p hp).2.1).choose_spec.1]
  decide

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
