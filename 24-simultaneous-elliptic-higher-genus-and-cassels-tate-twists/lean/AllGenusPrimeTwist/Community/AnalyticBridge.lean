import AllGenusPrimeTwist
import Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev
import Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Analytic bridges connecting the community-proved Grenié–Molteni multiquadratic
Chebotarev constants, real quadratic character orthogonality, prime-power stripping,
and Abel partial summation directly into `AllGenusPrimeTwist.Window` and the flagship
short-window twist theorems. -/
noncomputable section
namespace AllGenusPrimeTwist.Community

open AllGenusPrimeTwist AllGenusPrimeTwist.Local AllGenusPrimeTwist.Window

/-- The logarithmic integral `li(t) = ∫₂ᵗ du / log u`. -/
def logIntegral (t : ℝ) : ℝ :=
  intervalIntegral (fun u : ℝ => (1 : ℝ) / Real.log u) (2 : ℝ) t MeasureTheory.volume

/-- The explicit Grenié–Molteni Cor. 1.2 error bracket at modulus scale `8N`. -/
def grenieMolteniBracket (N : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt t *
    ((1 / (2 * Real.pi) + 3 / Real.log t) * Real.log (8 * (N : ℝ)) +
      Real.log t / (8 * Real.pi) + 1 / (4 * Real.pi) + 6 / Real.log t)

/-- The Chebyshev log-weighted prime-class sum `θ_{N,p,a}(u)`. -/
def thetaClass {m : ℕ} (N : ℕ) (p : Fin m → ℕ) (a : Tag m) (u : ℝ) : ℝ := by
  classical
  exact ((Finset.Icc 2 (Nat.floor u)).filter (inClass N p a)).sum (fun n => Real.log (n : ℝ))

/-- Primes up to `X` coprime to `2N`. -/
def goodPrimes (N X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun q => q.Prime ∧ Nat.Coprime q (2 * N))

/-- Real quadratic character on odd integers coprime to `∏ p_i`. -/
def quadChar {m : ℕ} (p : Fin m → ℕ) (hp : ∀ i : Fin m, Nat.Prime (p i))
    (e₁ e₂ : Bool) (S : Finset (Fin m)) (q : ℕ) : ℤ :=
  (if e₁ ∧ q % 4 = 3 then (-1 : ℤ) else 1) *
    (if e₂ ∧ (q % 8 = 3 ∨ q % 8 = 5) then (-1 : ℤ) else 1) *
    S.prod (fun i => @legendreSym (p i) ⟨hp i⟩ (q : ℤ))

private lemma signed_eq_sgn_mul {m : ℕ} (a : Tag m) (q : ℕ) :
    signed a q = (if a.branch.1 then (-1 : ℤ) else 1) * (q : ℤ) := by
  unfold signed
  cases a.branch.1 <;> simp

private lemma signed_mod_eight_iff {m : ℕ} (a : Tag m) (q : ℕ) :
    signed a q % 8 = (2 * (a.branch.2.val : ℤ) + 1) ↔
      ((signed a q : ℤ) : ZMod 8) = ((2 * a.branch.2.val + 1 : ℕ) : ZMod 8) := by
  have hlt : 2 * a.branch.2.val + 1 < 8 := by have := a.branch.2.isLt; omega
  have hcast : ((2 * a.branch.2.val + 1 : ℕ) : ZMod 8) =
      (((2 * (a.branch.2.val : ℤ) + 1 : ℤ)) : ZMod 8) := by push_cast; rfl
  rw [hcast, ZMod.intCast_eq_intCast_iff, Int.ModEq]
  have hr : (2 * (a.branch.2.val : ℤ) + 1) % (8 : ℕ) = 2 * (a.branch.2.val : ℤ) + 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  change signed a q % (8 : ℕ) = 2 * (a.branch.2.val : ℤ) + 1 ↔
    signed a q % (8 : ℕ) = (2 * (a.branch.2.val : ℤ) + 1) % (8 : ℕ)
  rw [hr]

private lemma filter_icc_inClass_eq_primes {m : ℕ} (N : ℕ) (p : Fin m → ℕ)
    (a : Tag m) (t : ℕ) :
    letI := Classical.propDecidable
    (Finset.Icc 2 (Nat.floor (t : ℝ))).filter (inClass N p a) = primes N p a t := by
  classical
  ext q
  simp only [Nat.floor_natCast, primes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_, hle⟩, hq⟩
    exact ⟨hle, hq⟩
  · rintro ⟨hle, hq⟩
    exact ⟨⟨hq.1.two_le, hle⟩, hq⟩

/-- **Bridge 1a**: Exact tag residue-class cardinality and density `1 / Window.degree m`
in `Finset.range (8 * ∏ p_i)`, discharged directly from the harvested multiquadratic theorem. -/
theorem tag_density_eq_inv_degree {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (a : Tag m) :
    letI := Classical.propDecidable
    let Q : ℕ := 8 * Finset.univ.prod p
    let tagSet : Finset ℕ := (Finset.range Q).filter (fun q =>
      Nat.Coprime q Q ∧
      signed a q % 8 = (2 * (a.branch.2.val : ℤ) + 1) ∧
      ∀ i : Fin m, i ∈ a.flips ↔ ¬ IsSquare ((signed a q : ℤ) : ZMod (p i)))
    Nat.totient Q = 4 * Finset.univ.prod (fun i : Fin m => p i - 1) ∧
    tagSet.card = Finset.univ.prod (fun i : Fin m => (p i - 1) / 2) ∧
    (tagSet.card : ℝ) / (Nat.totient Q : ℝ) = 1 / degree m := by
  dsimp only
  have h1 := (Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev).1
    m p hp ho hi
  obtain ⟨htot, htag⟩ := h1
  obtain ⟨hcard, hdens⟩ := htag a.branch.1 a.branch.2 a.flips
  have hset :
      @Finset.filter ℕ (fun q =>
        Nat.Coprime q (8 * Finset.univ.prod p) ∧
        signed a q % 8 = (2 * (a.branch.2.val : ℤ) + 1) ∧
        ∀ i : Fin m, i ∈ a.flips ↔ ¬ IsSquare ((signed a q : ℤ) : ZMod (p i)))
        (fun _ => Classical.propDecidable _) (Finset.range (8 * Finset.univ.prod p)) =
      @Finset.filter ℕ (fun q =>
        Nat.Coprime q (8 * Finset.univ.prod p) ∧
        ((((if a.branch.1 then (-1 : ℤ) else 1) * (q : ℤ) : ℤ) : ZMod 8) =
          ((2 * a.branch.2.val + 1 : ℕ) : ZMod 8)) ∧
        ∀ i : Fin m, i ∈ a.flips ↔
          ¬ IsSquare (((if a.branch.1 then (-1 : ℤ) else 1) * (q : ℤ) : ℤ) : ZMod (p i)))
        (fun _ => Classical.propDecidable _) (Finset.range (8 * Finset.univ.prod p)) := by
    ext q
    simp only [Finset.mem_filter, ← signed_eq_sgn_mul a q, signed_mod_eight_iff a q]
  refine ⟨htot, ?_, ?_⟩
  · rw [show _ = _ from congrArg Finset.card hset]
    convert hcard
  · rw [degree, show _ = _ from congrArg Finset.card hset]
    convert hdens

/-- **Bridge 1b**: Exact multiquadratic conductor–discriminant average strictly below
`Real.log (8 * ∏ p_i) ≤ Real.log (8 * N)`. -/
theorem multiquadratic_conductor_average_lt_log_eight_N {m N : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hn : 1 ≤ N) (hd : Finset.univ.prod p ∣ N) :
    let Q : ℕ := 8 * Finset.univ.prod p
    let cond2 : Bool → Bool → ℕ := fun e₁ e₂ => if e₂ then 8 else if e₁ then 4 else 1
    let cond : Bool → Bool → Finset (Fin m) → ℕ := fun e₁ e₂ S => cond2 e₁ e₂ * S.prod p
    ((Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
        (fun x => Real.log (cond x.1 x.2.1 x.2.2 : ℝ))) / degree m =
      2 * Real.log 2 + (1 / 2 : ℝ) * Finset.univ.sum (fun i : Fin m => Real.log (p i : ℝ)) ∧
    2 * Real.log 2 + (1 / 2 : ℝ) * Finset.univ.sum (fun i : Fin m => Real.log (p i : ℝ)) <
      Real.log (Q : ℝ) ∧
    Real.log (Q : ℝ) ≤ Real.log (8 * (N : ℝ)) := by
  have h2 := (Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev).2.1
    m N p hp ho hi hn hd
  refine ⟨?_, h2.2.1, h2.2.2⟩
  rw [degree, ← h2.1]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rcases x with ⟨e₁, e₂, S⟩
  cases e₁ <;> cases e₂ <;> simp

/-- **Bridge 1c**: Deduce `AllGenusPrimeTwist.Window.Chebotarev N p X` directly from
the explicit Grenié–Molteni Cor. 1.2 error bracket at `t ∈ {X, 2X}`. -/
theorem chebotarev_of_grenie_molteni {m : ℕ} (N : ℕ) (p : Fin m → ℕ) (X : ℕ)
    (hn : 1 ≤ N) (hx : 2 ≤ X)
    (hdom : 576 * (4 : ℝ) ^ m * height N X ^ 4 ≤ (X : ℝ))
    (hgm : ∀ a : Tag m, ∀ t : ℕ, t = X ∨ t = 2 * X →
      |((primes N p a t).card : ℝ) - logIntegral (t : ℝ) / degree m| ≤
        grenieMolteniBracket N (t : ℝ)) :
    Chebotarev N p X := by
  have h3 := (Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev).2.2.1
  have hli : (X : ℝ) ≤ (logIntegral (2 * (X : ℝ)) - logIntegral (X : ℝ)) * Real.log (2 * (X : ℝ)) :=
    h3.1 X hx
  have hcol := h3.2 m N X hn hx hdom
  refine ⟨fun t => logIntegral (t : ℝ), ?_, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hli
  · intro a t ht
    have htR : (t : ℝ) = (X : ℝ) ∨ (t : ℝ) = 2 * (X : ℝ) := by
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by push_cast; rfl)
    have hcoeff := hcol.2.2 (t : ℝ) htR
    have hbr : grenieMolteniBracket N (t : ℝ) ≤ Real.sqrt (t : ℝ) * height N X :=
      mul_le_mul_of_nonneg_left hcoeff (Real.sqrt_nonneg _)
    exact (hgm a t ht).trans hbr

/-- **Bridge 1d**: Explicit `X = ⌊N^η⌋` short-window threshold for arbitrary `η ∈ (0, 1]`. -/
theorem short_window_eta_cutoff {m N : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hn : 1 ≤ N) (hd : Finset.univ.prod p ∣ N)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : Real.exp (3 * (4 : ℝ) ^ (3 / η)) ≤ (N : ℝ)) :
    let X : ℕ := Nat.floor ((N : ℝ) ^ η)
    Nat.factorial m ≤ N ∧ 2 ≤ X ∧ 576 * (4 : ℝ) ^ m * height N X ^ 4 ≤ (X : ℝ) := by
  have h4 := (Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev).2.2.2
    m N p hp ho hi hn hd
  obtain ⟨hX, hdom⟩ := h4.2 η hη0 hη1 hN
  exact ⟨h4.1, hX, hdom⟩

/-- **Bridge 1e**: Short-window `X = ⌊N^η⌋` corollary of `AllGenusPrimeTwist.all_genus_prime_twist`
taking only the explicit Grenié–Molteni Cor. 1.2 bracket (no manual `Chebotarev` or threshold). -/
theorem all_genus_prime_twist_short_window_eta {m g N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hn : 1 ≤ N) (hd : Finset.univ.prod p ∣ N)
    (L : ∀ a : Tag m, ℕ → Localization.Chart M a)
    (iso : ∀ a q, inClass N p a q → Localization.Isotropic (L a q))
    (ram : ∀ a q, inClass N p a q → Localization.Ramified (L a q))
    (rank sha : ℤ → ℕ)
    (kummer : ∀ a q, inClass N p a q →
      Module.finrank Block.F (Localization.kernel (L a q)) =
        2 * g + rank (signed a q) + sha (signed a q))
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
        ((r = 1 → Even (sha (signed a q))) →
          rank (signed a q) = r ∧ sha (signed a q) = 0)) ∧
      2 ≤ X ∧
      (X : ℝ) / (8 * 2 ^ m * Real.log (2 * (X : ℝ))) ≤ (interval N p a X).card := by
  dsimp only
  set X : ℕ := Nat.floor ((N : ℝ) ^ η)
  obtain ⟨_, hX, hdom⟩ := short_window_eta_cutoff p hp ho hi hn hd η hη0 hη1 hN
  have hCheb : Chebotarev N p X := chebotarev_of_grenie_molteni N p X hn hX hdom hgm
  obtain ⟨a, hall, hshort⟩ :=
    all_genus_prime_twist L iso ram rank sha kummer r hr hc
  exact ⟨a, hall, hX, hshort X hn hX hdom hCheb⟩

/-- **Bridge 1f**: Short-window `X = ⌊N^η⌋` corollary of `AllGenusPrimeTwist.nested_prime_twist`. -/
theorem nested_prime_twist_short_window_eta {m g k N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hn : 1 ≤ N) (hd : Finset.univ.prod p ∣ N)
    {f : ℕ → ℕ} (h : Sample.pattern g f) (C : Construction.Nested M k f)
    (flip : ∀ a, ∃ b i, Block.Exchange (matrix M a) (matrix M b) i)
    (A : Twist.Arithmetic M N p) (r : ℕ) (hr : r ≤ 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : Real.exp (3 * (4 : ℝ) ^ (3 / η)) ≤ (N : ℝ))
    (hgm : ∀ a : Tag m, ∀ t : ℕ,
      t = Nat.floor ((N : ℝ) ^ η) ∨ t = 2 * Nat.floor ((N : ℝ) ^ η) →
      |((primes N p a t).card : ℝ) - logIntegral (t : ℝ) / degree m| ≤
        grenieMolteniBracket N (t : ℝ)) :
    let X : ℕ := Nat.floor ((N : ℝ) ^ η)
    ∃ a : Tag m, (∀ B : ℕ, ∃ q > B, inClass N p a q) ∧
      (∀ q, inClass N p a q → Module.finrank Block.F (A.sel a q) = 2 * g + r ∧
        ((r = 1 → Even (A.sha (signed a q))) →
          A.rank (signed a q) = r ∧ A.sha (signed a q) = 0)) ∧
      2 ≤ X ∧
      (X : ℝ) / (8 * 2 ^ m * Real.log (2 * (X : ℝ))) ≤ (interval N p a X).card := by
  dsimp only
  set X : ℕ := Nat.floor ((N : ℝ) ^ η)
  obtain ⟨_, hX, hdom⟩ := short_window_eta_cutoff p hp ho hi hn hd η hη0 hη1 hN
  have hCheb : Chebotarev N p X := chebotarev_of_grenie_molteni N p X hn hX hdom hgm
  obtain ⟨a, hinf, hall, hshort⟩ := nested_prime_twist hp ho hi hn h C flip A r hr
  exact ⟨a, hinf, hall, hX, hshort X hX hdom hCheb⟩

/-- **Bridge 2a**: Exact `4 * 2^m` real quadratic character orthogonality decomposition of
`AllGenusPrimeTwist.Window.primes N p a X`. -/
theorem primes_card_character_expansion {m N : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2)
    (hd : Finset.univ.prod p ∣ N) (a : Tag m) :
    ∃ c : Bool → Bool → Finset (Fin m) → ℤ,
      (∀ e₁ e₂ S, c e₁ e₂ S = 1 ∨ c e₁ e₂ S = -1) ∧
      ∀ X : ℕ,
        (4 * (2 : ℤ) ^ m) * ((primes N p a X).card : ℤ) =
          (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum (fun x =>
            c x.1 x.2.1 x.2.2 *
              (goodPrimes N X).sum (fun q => quadChar p hp x.1 x.2.1 x.2.2 q)) := by
  classical
  have hchar := (Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi).1
    m p hp ho a.branch.1 a.branch.2 a.flips
  obtain ⟨c, hcsign, horth⟩ := hchar
  refine ⟨c, hcsign, fun X => ?_⟩
  have hpt : ∀ q ∈ goodPrimes N X,
      (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
          (fun x => c x.1 x.2.1 x.2.2 * quadChar p hp x.1 x.2.1 x.2.2 q) =
        if inClass N p a q then 4 * (2 : ℤ) ^ m else 0 := by
    intro q hq
    simp only [goodPrimes, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨_, hqpr, hqcop⟩ := hq
    have hqodd : q % 2 = 1 := by
      have h2 : ¬ 2 ∣ q := fun h => by
        have hcop2 : Nat.Coprime q 2 := (Nat.coprime_mul_iff_right.mp hqcop).1
        have h1 : 2 ∣ Nat.gcd q 2 := Nat.dvd_gcd h dvd_rfl
        rw [hcop2.gcd_eq_one] at h1
        exact Nat.Prime.not_dvd_one Nat.prime_two h1
      omega
    have hqndvd : ∀ i : Fin m, ¬ (p i ∣ q) := by
      intro i hi
      have hdivN : p i ∣ N := dvd_trans (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hd
      have hcopN : Nat.Coprime q N := (Nat.coprime_mul_iff_right.mp hqcop).2
      have h1 : p i ∣ Nat.gcd q N := Nat.dvd_gcd hi hdivN
      rw [hcopN.gcd_eq_one] at h1
      exact (hp i).not_dvd_one h1
    have hstep := horth q hqodd hqndvd
    have hiff : inClass N p a q ↔
        ((((if a.branch.1 then (-1 : ℤ) else 1) * (q : ℤ) : ℤ) : ZMod 8) =
            ((2 * a.branch.2.val + 1 : ℕ) : ZMod 8)) ∧
          (∀ i : Fin m, i ∈ a.flips ↔
            ¬ IsSquare (((if a.branch.1 then (-1 : ℤ) else 1) * (q : ℤ) : ℤ) : ZMod (p i))) := by
      simp only [inClass, hqpr, true_and, ← signed_eq_sgn_mul a q, signed_mod_eight_iff a q]
      exact ⟨fun h => h.2, fun h => ⟨hqcop, h⟩⟩
    have hlhs :
        (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
          (fun x => c x.1 x.2.1 x.2.2 * quadChar p hp x.1 x.2.1 x.2.2 q) =
        (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum (fun x =>
          c x.1 x.2.1 x.2.2 *
            ((@ite ℤ (x.1 = true ∧ q % 4 = 3) (Classical.propDecidable _) (-1) 1) *
             (@ite ℤ (x.2.1 = true ∧ (q % 8 = 3 ∨ q % 8 = 5)) (Classical.propDecidable _) (-1) 1) *
             x.2.2.prod (fun i => @legendreSym (p i) ⟨hp i⟩ (q : ℤ)))) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      unfold quadChar
      congr 1
      convert rfl
    rw [hlhs, hstep]
    exact ite_congr (propext (by convert hiff.symm)) (fun _ => rfl) (fun _ => rfl)
  have hfilt : (goodPrimes N X).filter (inClass N p a) = primes N p a X := by
    ext q
    simp only [goodPrimes, primes, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨⟨hr, _, _⟩, hin⟩ => ⟨hr, hin⟩, fun ⟨hr, hin⟩ => ⟨⟨hr, hin.1, hin.2.1⟩, hin⟩⟩
  have hsum_eq :
      (goodPrimes N X).sum (fun q =>
        (Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
          (fun x => c x.1 x.2.1 x.2.2 * quadChar p hp x.1 x.2.1 x.2.2 q)) =
      (4 * (2 : ℤ) ^ m) * ((primes N p a X).card : ℤ) := by
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm, hfilt]
  rw [← hsum_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]

/-- **Bridge 2b**: Explicit prime-power deletion bound (`ψ - θ ≤ 2 √x log x`). -/
theorem prime_power_strip_bound (x : ℝ) (hx : 2 ≤ x) :
    letI := Classical.propDecidable
    let S : Finset ℕ := (Finset.range (Nat.floor x + 1)).filter
      (fun n => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ n = p ^ k)
    0 ≤ S.sum (fun n => Real.log (Nat.minFac n : ℝ)) ∧
    S.sum (fun n => Real.log (Nat.minFac n : ℝ)) ≤ 2 * Real.sqrt x * Real.log x :=
  (Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi).2.1 x hx

/-- **Bridge 2c**: Exact Abel partial summation identity for `Window.primes N p a t`,
directly wiring Task 2 into `AllGenusPrimeTwist.Window.primes`. -/
theorem primes_abel_identity {m : ℕ} (N : ℕ) (p : Fin m → ℕ) (a : Tag m)
    (t : ℕ) (ht : 2 ≤ t) :
    ((primes N p a t).card : ℝ) - logIntegral (t : ℝ) / degree m =
      (thetaClass N p a (t : ℝ) - (t : ℝ) / degree m) / Real.log (t : ℝ) +
        2 / (degree m * Real.log 2) +
        intervalIntegral
          (fun u : ℝ => (thetaClass N p a u - u / degree m) / (u * (Real.log u) ^ 2))
          (2 : ℝ) (t : ℝ) MeasureTheory.volume := by
  classical
  have hδ : 0 < (1 : ℝ) / degree m := by unfold degree; positivity
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hab := (Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi).2.2
    (inClass N p a) ((1 : ℝ) / degree m) (t : ℝ) hδ htR
  have hid := hab.1
  have hcard : (((Finset.Icc 2 (Nat.floor (t : ℝ))).filter (inClass N p a)).card : ℝ) =
      ((primes N p a t).card : ℝ) := by
    rw [filter_icc_inClass_eq_primes]
  have hsub : ∀ u : ℝ, (1 : ℝ) / degree m * u = u / degree m := fun u => by ring
  have h2 : 2 * ((1 : ℝ) / degree m) / Real.log 2 = 2 / (degree m * Real.log 2) := by ring
  simpa only [hcard, thetaClass, logIntegral, one_div_mul_eq_div, hsub, h2] using hid

/-- **Bridge 2d**: Deduce `AllGenusPrimeTwist.Window.Chebotarev N p X` directly from
a continuous Chebyshev `θ_{N,p,a}` error envelope `E` on `[2, 2X]`. -/
theorem chebotarev_of_theta_error {m : ℕ} (N : ℕ) (p : Fin m → ℕ) (X : ℕ)
    (hx : 2 ≤ X) (E : ℝ → ℝ) (hEcont : ContinuousOn E (Set.Icc 2 (2 * (X : ℝ))))
    (hθ : ∀ a : Tag m, ∀ u ∈ Set.Icc (2 : ℝ) (2 * (X : ℝ)),
      |thetaClass N p a u - u / degree m| ≤ E u)
    (hEbd : ∀ t : ℕ, t = X ∨ t = 2 * X →
      E (t : ℝ) / Real.log (t : ℝ) + 2 / (degree m * Real.log 2) +
        intervalIntegral (fun u : ℝ => E u / (u * (Real.log u) ^ 2))
          (2 : ℝ) (t : ℝ) MeasureTheory.volume ≤
        Real.sqrt (t : ℝ) * height N X) :
    Chebotarev N p X := by
  classical
  have hli : (X : ℝ) ≤ (logIntegral (2 * (X : ℝ)) - logIntegral (X : ℝ)) * Real.log (2 * (X : ℝ)) :=
    (Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev).2.2.1.1 X hx
  refine ⟨fun t => logIntegral (t : ℝ), ?_, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hli
  · intro a t ht
    have hδ : 0 < (1 : ℝ) / degree m := by unfold degree; positivity
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
      rcases ht with rfl | rfl
      · exact_mod_cast hx
      · have : 2 ≤ 2 * X := by omega
        exact_mod_cast this
    have htle : (t : ℝ) ≤ 2 * (X : ℝ) := by
      rcases ht with rfl | rfl
      · linarith
      · push_cast; linarith
    have hsub : Set.Icc (2 : ℝ) (t : ℝ) ⊆ Set.Icc (2 : ℝ) (2 * (X : ℝ)) :=
      Set.Icc_subset_Icc_right htle
    have hab := ((Conjectures.Erdos.Ms24AllgenusQuadraticCharacterOrthogonalityAndPsiToPi).2.2
      (inClass N p a) ((1 : ℝ) / degree m) (t : ℝ) hδ ht2).2 E (hEcont.mono hsub)
      (fun u hu => by
        simpa only [thetaClass, one_div_mul_eq_div] using hθ a u (hsub hu))
    have hcard : (((Finset.Icc 2 (Nat.floor (t : ℝ))).filter (inClass N p a)).card : ℝ) =
        ((primes N p a t).card : ℝ) := by
      rw [filter_icc_inClass_eq_primes]
    have h2 : 2 * ((1 : ℝ) / degree m) / Real.log 2 = 2 / (degree m * Real.log 2) := by ring
    have hab' : |((primes N p a t).card : ℝ) - logIntegral (t : ℝ) / degree m| ≤
        E (t : ℝ) / Real.log (t : ℝ) + 2 / (degree m * Real.log 2) +
          intervalIntegral (fun u : ℝ => E u / (u * (Real.log u) ^ 2))
            (2 : ℝ) (t : ℝ) MeasureTheory.volume := by
      simpa only [hcard, logIntegral, one_div_mul_eq_div, h2] using hab
    exact hab'.trans (hEbd t ht)

end AllGenusPrimeTwist.Community
end
