import AllGenusPrimeTwist.Community.AnalyticBridge
import AllGenusPrimeTwist.Community.LocalAndParityBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Unified community glue assembly for `AllGenusPrimeTwist`: combines the Grenié–Molteni
`X = ⌊N^η⌋` short-window bridge and the Poonen–Stoll alternating-pairing parity discharge
into single-call flagship corollaries of `all_genus_prime_twist` and `nested_prime_twist`. -/
noncomputable section
namespace AllGenusPrimeTwist.Community

open AllGenusPrimeTwist AllGenusPrimeTwist.Local AllGenusPrimeTwist.Window

/-- **Unified Flagship Assembly**: `AllGenusPrimeTwist.all_genus_prime_twist` with BOTH
the `Even (sha)` rank-1 parity hypothesis discharged via Poonen–Stoll alternating pairings
AND the short-window `X = ⌊N^η⌋` bound discharged directly from the Grenié–Molteni Cor. 1.2
error bracket (zero abstract `Window.Chebotarev`, zero manual threshold check). -/
theorem all_genus_prime_twist_community_closed {m g N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hn : 1 ≤ N) (hd : Finset.univ.prod p ∣ N)
    (L : ∀ a : Tag m, ℕ → Localization.Chart M a)
    (iso : ∀ a q, inClass N p a q → Localization.Isotropic (L a q))
    (ram : ∀ a q, inClass N p a q → Localization.Ramified (L a q))
    (rank sha : ℤ → ℕ)
    (kummer : ∀ a q, inClass N p a q →
      Module.finrank Block.F (Localization.kernel (L a q)) =
        2 * g + rank (signed a q) + sha (signed a q))
    (ct : ∀ a q, inClass N p a q → FiniteAlternatingGroup (sha (signed a q)))
    (r : ℕ) (hr : r ≤ 1) (hc : certified M r)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : Real.exp (3 * (4 : ℝ) ^ (3 / η)) ≤ (N : ℝ))
    (hgm : ∀ a : Tag m, ∀ t : ℕ,
      t = Nat.floor ((N : ℝ) ^ η) ∨ t = 2 * Nat.floor ((N : ℝ) ^ η) →
      |((primes N p a t).card : ℝ) - logIntegral (t : ℝ) / degree m| ≤
        grenieMolteniBracket N (t : ℝ)) :
    let X : ℕ := Nat.floor ((N : ℝ) ^ η)
    ∃ a : Tag m,
      (∀ q, inClass N p a q → Module.finrank Block.F (Localization.kernel (L a q)) = 2 * g + r ∧
        rank (signed a q) = r ∧ sha (signed a q) = 0) ∧
      2 ≤ X ∧
      (X : ℝ) / (8 * 2 ^ m * Real.log (2 * (X : ℝ))) ≤ (interval N p a X).card := by
  dsimp only
  set X : ℕ := Nat.floor ((N : ℝ) ^ η)
  obtain ⟨_, hX, hdom⟩ := short_window_eta_cutoff p hp ho hi hn hd η hη0 hη1 hN
  have hCheb : Chebotarev N p X := chebotarev_of_grenie_molteni N p X hn hX hdom hgm
  obtain ⟨a, hall, hshort⟩ :=
    all_genus_prime_twist_of_alternating_sha L iso ram rank sha kummer ct r hr hc
  exact ⟨a, hall, hX, hshort X hn hX hdom hCheb⟩

/-- **Unified Nested Family Assembly**: `AllGenusPrimeTwist.nested_prime_twist` with BOTH
Poonen–Stoll alternating-pairing parity discharge AND `X = ⌊N^η⌋` Grenié–Molteni closure. -/
theorem nested_prime_twist_community_closed {m g k N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hn : 1 ≤ N) (hd : Finset.univ.prod p ∣ N)
    {f : ℕ → ℕ} (h : Sample.pattern g f) (C : Construction.Nested M k f)
    (flip : ∀ a, ∃ b i, Block.Exchange (matrix M a) (matrix M b) i)
    (A : Twist.Arithmetic M N p)
    (ct : ∀ a q, inClass N p a q → FiniteAlternatingGroup (A.sha (signed a q)))
    (r : ℕ) (hr : r ≤ 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : Real.exp (3 * (4 : ℝ) ^ (3 / η)) ≤ (N : ℝ))
    (hgm : ∀ a : Tag m, ∀ t : ℕ,
      t = Nat.floor ((N : ℝ) ^ η) ∨ t = 2 * Nat.floor ((N : ℝ) ^ η) →
      |((primes N p a t).card : ℝ) - logIntegral (t : ℝ) / degree m| ≤
        grenieMolteniBracket N (t : ℝ)) :
    let X : ℕ := Nat.floor ((N : ℝ) ^ η)
    ∃ a : Tag m, (∀ B : ℕ, ∃ q > B, inClass N p a q) ∧
      (∀ q, inClass N p a q → Module.finrank Block.F (A.sel a q) = 2 * g + r ∧
        A.rank (signed a q) = r ∧ A.sha (signed a q) = 0) ∧
      2 ≤ X ∧
      (X : ℝ) / (8 * 2 ^ m * Real.log (2 * (X : ℝ))) ≤ (interval N p a X).card := by
  dsimp only
  set X : ℕ := Nat.floor ((N : ℝ) ^ η)
  obtain ⟨_, hX, hdom⟩ := short_window_eta_cutoff p hp ho hi hn hd η hη0 hη1 hN
  have hCheb : Chebotarev N p X := chebotarev_of_grenie_molteni N p X hn hX hdom hgm
  obtain ⟨a, hinf, hall, hshort⟩ := nested_prime_twist hp ho hi hn h C flip A r hr
  refine ⟨a, hinf, fun q hq => ?_, hX, hshort X hX hdom hCheb⟩
  obtain ⟨hsel, hrank⟩ := hall q hq
  obtain ⟨hrk, hsha⟩ := hrank (fun _ => even_two_rank_of_alternating_pairing (ct a q hq))
  exact ⟨hsel, hrk, hsha⟩

end AllGenusPrimeTwist.Community
end
