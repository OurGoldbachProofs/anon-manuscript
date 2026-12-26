import TwistCompatibility.Genus2.DyadicH.SixBasis

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open PadicGeneral (centered square_nat separated_nat fill Ramifies)
open Family (Primes height period height_gt height_square Admissible places systemDimension
  LocalData Fiber)
open Module
local notation "𝔽" => ZMod 2
variable {L : Finset ℕ} {a : ℤ}

theorem height_four (H : Primes L) (hne : L.Nonempty) : 4 ∣ height L := by
  obtain ⟨p,hp⟩ := hne
  have h3 := (H p hp).2
  have hd : p-1 ∣ period L := Finset.dvd_lcm hp
  have hl : 2 ≤ period L := le_trans (by omega : 2 ≤ p-1) (Nat.le_of_dvd (Family.period_pos H) hd)
  exact pow_dvd_pow 2 hl

theorem height_even (H : Primes L) (hne : L.Nonempty) :
    FourDivides (height L : ℚ_[2]) := by
  obtain ⟨u,hu⟩ := height_four H hne
  refine ⟨u,?_⟩
  rw [hu,Nat.cast_mul,PadicInt.coe_natCast,Nat.cast_ofNat]

theorem lead_ne (ha : Squarefree a.natAbs) : ((2*a : ℤ) : ℚ_[2]) ≠ 0 := by
  rw [Int.cast_mul]
  exact mul_ne_zero two_ne (Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp ha.ne_zero))

def model (L : Finset ℕ) (a : ℤ) := space (centered (height L : ℚ_[2])) ((2*a : ℤ) : ℚ_[2])

theorem height_table (H : Primes L) (hne : L.Nonempty) (ha : Squarefree a.natAbs) :
    model L a = (table (cl2 ((2*a : ℤ) : ℚ_[2])) (cl2 (1+(height L : ℚ_[2])))).map project := by
  rw [model,space,exact_image (separated_nat (height_gt H)) (square_nat (height_square H hne))
    (height_even H hne) (lead_ne ha)]

theorem height_admissible (H : Primes L) (hne : L.Nonempty) (ha : Squarefree a.natAbs) :
    Admissible (model L a) :=
  admissible (separated_nat (height_gt H)) (square_nat (height_square H hne))
    (height_even H hne) (lead_ne ha)

/-- A nonempty prime set already contradicts a universal rank-four bound. -/
theorem exceeds_four :
    finrank 𝔽 (image (centered 4) 2) = 6 ∧ ¬finrank 𝔽 (space (centered 4) 2) ≤ 4 := by
  have hs : PadicGeneral.Separated (4 : ℚ_[2]) := by
    simpa using (separated_nat (p := 2) (n := 4) (by decide))
  have hv : FourDivides 4 := ⟨1,by simp⟩
  have he := dimension hs ⟨2,by norm_num⟩ hv two_ne
  rw [projection_dimension,he]
  decide

def install (L : Finset ℕ) (a : ℤ) (M : LocalData) : LocalData := fun q =>
  if h : q = 2 then h.symm ▸ (model L a : Submodule 𝔽 (Fiber (Family.width 2))) else M q

theorem install_two (L : Finset ℕ) (a : ℤ) (M : LocalData) :
    install L a M 2 = model L a := rfl

theorem loss_with_dyadic (H : Primes L) (hne : L.Nonempty) (ha : Squarefree a.natAbs)
    {j : ℕ} (hj : a.natAbs.primeFactors.card ≤ j) (M : LocalData)
    (hm : ∀ q ∈ places L a, q ≠ 2 → ¬(q ∈ L ∧ ¬q ∣ a.natAbs) →
      ¬Ramifies q a → Admissible (M q)) :
    L.card - j ≤ systemDimension (places L a)
      (Family.PadicH.install H a (fill L a (install L a M))) := by
  apply PadicGeneral.loss_with_ramification H hne ha hj
  intro q hq hu hr
  by_cases h : q = 2
  · subst q
    exact height_admissible H hne ha
  rw [install,dite_eq_right h]
  exact hm q hq h hu hr

end TwistCompatibility.Genus2.DyadicH
