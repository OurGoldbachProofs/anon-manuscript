import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbProjectiveSmooth
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbExamples
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
def TotalAll (ℓ : ℕ) [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)
    (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ x y z : Option K, Multi.occurs x ∧ Multi.occurs y ∧ Multi.occurs z ∧
    ∃ u, Multi.member D L u x y z

namespace Multi
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)

theorem fibre {K : Type*} [Field K] [CharZero K] :
    (∃ u : Option K, member D L u (some 1) (some 1) (some 1)) ↔ Family.Soluble D L K := by
  have q (r : K) : member D L (some r) (some 1) (some 1) (some 1) ↔
      ∃ j, r^ℓ=(Family.rad D L j:K) := by
    have n : (scale D L:K) ≠ 0 := by exact_mod_cast scale_ne D L
    have v : (1:K)+1 ≠ 0 := by norm_num
    have e : (1:K)+1+1-3=0 := by norm_num
    simp [member,eqn,weight,s,t,e,v,n,value,Finset.prod_eq_zero_iff,sub_eq_zero]
    constructor
    · rintro (e|⟨i,e⟩)
      · exact ⟨none,e⟩
      · exact ⟨some i,e⟩
    · rintro ⟨_|i,e⟩
      · exact .inl e
      · exact .inr ⟨i,e⟩
  constructor
  · rintro ⟨_|r,h⟩
    · norm_num [member,eqn,weight,s,t] at h
    obtain ⟨j,e⟩ := (q r).mp h
    exact ⟨j,r,e⟩
  · rintro ⟨j,r,e⟩
    exact ⟨some r,(q r).mpr ⟨j,e⟩⟩

theorem lift {K : Type*} [Field K] [CharZero K] (h : Family.Soluble D L K) :
    TotalAll ℓ D L K := by
  have a : occurs (some (1:K)) := ⟨none,one_ne_zero,rfl⟩
  exact ⟨_,_,_,a,a,a,(fibre D L).mpr h⟩

theorem exact_divisibility : TotalAll ℓ D L ℚ ↔ ℓ ∣ L.length := by
  rw [← Family.exact_divisibility D L]
  refine ⟨?_,lift D L⟩
  rintro ⟨x,y,z,b,c,d,h⟩
  rw [rational b,rational c,rational d] at h
  exact (fibre D L).mp h

def Outcome (k : ℕ) := TotalAll ℓ D L ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], TotalAll ℓ D L ℚ_[p]) ∧
    (TotalAll ℓ D L ℚ ↔ ℓ ∣ k)

theorem allPlaces {k : ℕ} (h : L.length=k) : Outcome D L k :=
  ⟨lift D L (Family.real_point D L),fun p _ => lift D L (Family.padic_point D L p),
   h ▸ exact_divisibility D L⟩

theorem everyPrime (p : ℕ) [Fact p.Prime] : ∃ d : Family.Data p, ∀ l, Outcome d l l.length ∧
    ∀ (K : Type) [Field K] [CharZero K] (u x y z : Option K),
      member d l u x y z → ¬critical d l u x y z := by
  obtain ⟨d⟩ := Family.parameters_exist p
  exact ⟨d,fun l => ⟨allPlaces d l rfl,fun _ _ _ => smooth d l⟩⟩

theorem separation {X : Type} (k : ¬ℓ ∣ L.length)
    (g : Comparison.Lefschetz (Family.Adeles D L) X) :
    ¬TotalAll ℓ D L ℚ ∧ (∅ : Set X) ⊂ Comparison.survives g ∧
    ∀ P : Family.Adeles D L, Family.pairing D L P = ↑(L.length/ℓ:ℚ) ∧
      Family.pairing D L P ≠ 0 := by
  obtain ⟨P⟩ := Family.adeles_exist D L
  exact ⟨mt (exact_divisibility D L).mp k,Set.empty_ssubset.mpr ⟨_,Comparison.liftAll g P⟩,
    fun z => ⟨Family.pairing_value D L z,fun h => k
      ((Family.exact_divisibility D L).mp ((Family.pairing_detects D L z).mp h))⟩⟩

theorem window {k X H : ℕ} (room : PrimeWindow.Room k X H) (h : PrimeWindow.Endpoints X H) :
    ∃ l, PrimeWindow.Valid l k X H ∧ Outcome D l k := by
  obtain ⟨l,v⟩ := PrimeWindow.select_list room h
  exact ⟨l,v,allPlaces D l v.2.1⟩

open Certificates

def Both := ∀ k ≤ 7, Outcome D (small.take k) k ∧ Outcome D (large.take k) k

theorem examples : Both D := by
  intro k hk
  obtain ⟨a,b,_⟩ := Certificates.both D k hk
  exact ⟨allPlaces D _ a.2.1,allPlaces D _ b.2.1⟩

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem concrete : Both Certificates.two ∧ Both Certificates.three ∧ Both Certificates.five ∧ Both Certificates.seven :=
  ⟨examples _,examples _,examples _,examples _⟩
end Multi

end OddOrderTranscendentalBrauerAndEnriquesTowers
