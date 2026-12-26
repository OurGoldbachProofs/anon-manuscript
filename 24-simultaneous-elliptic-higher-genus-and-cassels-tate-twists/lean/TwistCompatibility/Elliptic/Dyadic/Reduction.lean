import TwistCompatibility.Elliptic.Dyadic.Valuation

noncomputable section
namespace TwistCompatibility.Elliptic.Dyadic
open Boundary (candidates generators units)
open Normalized (tail tail_valid)

theorem same_digit {m n : Nat} {x y : ℤ} (h : m%2 = n%2) (he : x ≡ y [ZMOD 8]) :
    digit m x = digit n y := by
  rw [digit,digit,h,he.eq]

theorem same_power {m n : Nat} (h : m = n ∨ 3 ≤ m ∧ 3 ≤ n) :
    (2:ℤ)^m ≡ 2^n [ZMOD 8] := by
  rcases h with rfl|⟨hm,hn⟩
  · exact Int.ModEq.refl _
  have h₁ : (2:ℤ)^m ≡ 0 [ZMOD 8] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow (2:ℤ) hm)
  have h₂ : (2:ℤ)^n ≡ 0 [ZMOD 8] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow (2:ℤ) hn)
  exact h₁.trans h₂.symm

theorem tail_torsion {t : Nat} (v : Nat) {u d u' d' : ℤ} (ht : 0 < t)
    (hu : u ≡ u' [ZMOD 8]) (hd : d ≡ d' [ZMOD 8]) :
    scaledTorsion v t u d = scaledTorsion v (tail t) u' d' := by
  have hg := tail_valid t ht
  have h₁ : (v+t)%2 = (v+tail t)%2 := by omega
  have h₂ : (v+t+v)%2 = (v+tail t+v)%2 := by omega
  have hp : (2:ℤ)^t ≡ 2^tail t [ZMOD 8] := by
    apply same_power
    unfold tail
    split <;> omega
  have h := hu.mul hd
  rw [scaledTorsion,scaledTorsion,same_digit h₂ (h.mul hd),same_digit h₁ h.neg,
    same_digit h₁ h,same_digit h₂ (h.mul ((hp.mul h).sub hd))]

theorem tail_trial {v t x : Nat} {u d u' d' : ℤ} (hv : v < 2) (ht : 0 < t)
    (hu : u ≡ u' [ZMOD 8]) (hd : d ≡ d' [ZMOD 8]) (hx : x ∈ candidates v (tail t)) :
    scaledTrial v t u d x = scaledTrial v (tail t) u' d' x := by
  have h₅ := (trial_factors hv ht hx).2.2.1
  have hp : (2:ℤ)^(v+t+2-trialVal x) ≡ 2^(v+tail t+2-trialVal x) [ZMOD 8] := by
    apply same_power
    unfold tail
    split <;> omega
  let m := min (trialVal x) (v+2)
  have hk := (Int.ModEq.refl ((2:ℤ)^(trialVal x-m)*trialUnit x)).sub
    ((Int.ModEq.refl ((2:ℤ)^(v+2-m))).mul hd)
  dsimp only [scaledTrial]
  rw [same_digit (m := trialVal x) (n := trialVal x) rfl
    ((Int.ModEq.refl (trialUnit x)).sub (hp.mul (hu.mul hd)))]
  exact congrArg (putTrial _ _) (same_digit (m := m) (n := m) rfl hk)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem finite_agreement : ∀ a : Fin 2, ∀ b : Fin 7, ∀ u ∈ units, ∀ d ∈ units,
    scaledTorsion a.val (b.val+1) u d ++
      (candidates a.val (b.val+1)).filterMap (scaledTrial a.val (b.val+1) u d) =
        generators a.val (b.val+1) u d := by
  decide +kernel

def representative (x : ℤ) := (x%8).toNat

theorem unit_rep {x : ℤ} (h : Odd x) :
    representative x ∈ units ∧ x ≡ representative x [ZMOD 8] := by
  have hx := Int.odd_iff.mp h
  simp only [representative,units,List.mem_cons,List.not_mem_nil,Int.ModEq]
  omega

/-- The big-valuation formula agrees with the bounded generator program.
No upper bound on the gap or either odd unit is required. -/
theorem reduction {v t : Nat} {u d : ℤ} (hv : v < 2) (ht : 0 < t) (hu : Odd u) (hd : Odd d) :
    unboundedGenerators v t u d = generators v (tail t) (representative u) (representative d) := by
  obtain ⟨hu',hu₈⟩ := unit_rep hu
  obtain ⟨hd',hd₈⟩ := unit_rep hd
  have h := tail_valid t ht
  have he := finite_agreement ⟨v,hv⟩ ⟨tail t-1,by omega⟩ _ hu' _ hd'
  simp only [Nat.sub_add_cancel h.1] at he
  rw [scale_eq hv ht hu hd,tail_torsion v ht hu₈ hd₈,← he]
  exact congrArg _ (List.filterMap_congr fun _ hx => tail_trial hv ht hu₈ hd₈ hx)

end TwistCompatibility.Elliptic.Dyadic
