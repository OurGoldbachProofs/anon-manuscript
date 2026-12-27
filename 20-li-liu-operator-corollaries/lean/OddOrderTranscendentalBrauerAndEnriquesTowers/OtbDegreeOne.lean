import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFields
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTotalThree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cycles
open Polynomial
instance charZero (E : Residue) : CharZero E.K :=
  charZero_of_injective_algebraMap (algebraMap ℚ E.K).injective
theorem special (p m k : ℕ) (hp : p.Prime) (hm : 0 < m) (hk : k ≠ 0)
    (disc : k^2*p+4=m^2) :
    ∃ (E : Residue) (a b : E.K), E.dim=4 ∧ b^2=a^3+a ∧ a ≠ 0 ∧
      a^2+m*a+1=0 ∧ Algebra.adjoin ℚ {a,b}=⊤ := by
  obtain ⟨E,r,s,h,hr,hs,g⟩ := biquadratic p m hp hm
  let a := ((k:E.K)*r-m)/2
  let b := a*s
  have d : (k:E.K)^2*p+4=(m:E.K)^2 := by exact_mod_cast disc
  have e : a^2+m*a+1=0 := by
    dsimp [a]; linear_combination (k:E.K)^2*hr/4+d/4
  have n : a ≠ 0 := by intro t; simp [t] at e
  refine ⟨E,a,b,h,?_,n,e,?_⟩
  · dsimp [b]; linear_combination a^2*hs-a*e
  let S := Algebra.adjoin ℚ {a,b}
  have A : a ∈ S := Algebra.subset_adjoin (by simp)
  have B : b ∈ S := Algebra.subset_adjoin (by simp)
  have R : r ∈ S := by
    have q : (k:E.K) ≠ 0 := by exact_mod_cast hk
    have v : r=algebraMap ℚ E.K ((k:ℚ)⁻¹)*(2*a+m) := by
      simp only [a,map_inv₀,map_natCast]
      field_simp
      ring
    rw [v]
    exact S.mul_mem (S.algebraMap_mem _) (S.add_mem (S.mul_mem (by simp) A) (S.natCast_mem _))
  have T : s ∈ S := by
    rw [show s= -(a+m)*b by dsimp [b]; linear_combination s*e]
    exact S.mul_mem (S.neg_mem (S.add_mem A (S.natCast_mem _))) B
  exact top_unique (g ▸ Algebra.adjoin_le (S:=S) (s:={r,s})
    (by intro v hv; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
        rcases hv with rfl|rfl <;> assumption) : ⊤ ≤ S)

theorem degreeFour (L : List ℕ) : ∃ E : Residue, E.dim=4 ∧ Total3 L E.K := by
  obtain ⟨E,a,b,h,e,n,q,_⟩ := special 13 11 3 (by decide) (by decide) (by decide) (by decide)
  push_cast at q
  refine ⟨E,h,some (-1),⟨a,b,e,n,by linear_combination -q⟩,1,0,0,0,?_,.inl one_ne_zero⟩
  simp

theorem degreeThree (L : List ℕ) (k : ¬3 ∣ L.length) :
    ∃ (E : Residue) (x : E.K), E.dim=3 ∧ x^3=↑((2^(L.length%3))^2:ℕ) ∧
      Algebra.adjoin ℚ {x}=⊤ ∧ Total3 L E.K := by
  let v : ℚ := ((2^(L.length%3))^2:ℕ)
  have g : Irreducible (X^3-C v) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
    intro y e
    have l := congrArg (padicValRat 2) e
    unfold v at l
    rw [Nat.cast_pow,Nat.cast_pow,padicValRat.pow,padicValRat.pow,padicValRat.pow,
      padicValRat.self (by decide)] at l
    norm_num at l
    omega
  obtain ⟨E,x,d,h,r⟩ := residue_root g
  have e : x^3=↑((2^(L.length%3))^2:ℕ) := by simpa [v,sub_eq_zero] using h
  refine ⟨E,x,d.trans (natDegree_X_pow_sub_C _),e,r,Three.pole ⟨-x,0,0,1,?_,.inr
    (.inr (.inr one_ne_zero))⟩⟩
  rw [show (-x)^3= -(x^3) by ring,e]
  ring

theorem cubicIndex (L : List ℕ) : Index (fun E => Total3 L E.K)=1 := by
  by_cases h : 3 ∣ L.length
  · let E : Residue := ⟨ℚ⟩
    have e : E.dim=1 := Module.finrank_self ℚ
    have d := index_dvd (@size (fun F => Total3 L F.K))
      ⟨E,Three.pole (Cubic.family_rational L h)⟩
    exact Nat.eq_one_of_dvd_one (e ▸ (show Index (fun E => Total3 L E.K) ∣ E.dim from d))
  obtain ⟨F,x,d,_,_,q⟩ := degreeThree L h
  exact minus _ ⟨F,d,q⟩ (degreeFour L)

theorem separation {X : Type} {L : List ℕ} (h : Cubic.Places L) (n : L.Nodup)
    (k : ¬3 ∣ L.length) (g : Comparison.Lefschetz (Three.Fibre L) X) :
    Index (fun E => Total3 L E.K)=1 ∧ (∅ : Set X) ⊂ Comparison.survives g ∧ ¬Total3 L ℚ := by
  obtain ⟨a,b,_⟩ := Three.separation h n k g
  exact ⟨cubicIndex L,b,a⟩
end Cycles
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
