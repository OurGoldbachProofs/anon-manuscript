import AllGenusPrimeTwist
import Conjectures.Erdos.Ms24AllgenusSchaeferDescentAndRealLagrangianImages
import Conjectures.Erdos.Ms24AllgenusPadicHilbertSymbolAndTateDuality
import Conjectures.Erdos.Ms24AllgenusPoonenStollAlternatingParityAndRootNumber
import Conjectures.Erdos.Ms24AllgenusStarInertiaSimplicityAndG2Polarization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Algebraic, local p-adic, and parity bridges connecting the community-proved
Poonen–Stoll alternating-pairing parity, quadratic Gauss sum / Eq. (10) root number,
actual `ℝ`/`ℚ_[2]`/`ℚ_[p]` Hilbert symbol conic isotropy, Schaefer `x - T` descent &
real complementary Lagrangians, and star-inertia / `g = 2` polarization directly
into `AllGenusPrimeTwist`. -/
noncomputable section
namespace AllGenusPrimeTwist.Community

open AllGenusPrimeTwist AllGenusPrimeTwist.Local AllGenusPrimeTwist.Symbols

/-! ### Bridge 3: Poonen–Stoll alternating Cassels–Tate pairing → `Even (sha)` & Eq. (10) -/

/-- A finite abelian group equipped with a nondegenerate alternating pairing into `ZMod n`
(abstracting finite `Ш[2^∞]` with the Cassels–Tate pairing). -/
structure FiniteAlternatingGroup (s : ℕ) where
  G : Type
  [group : AddCommGroup G]
  [fintype : Fintype G]
  exp : ℕ
  exp_pos : 1 ≤ exp
  exp_kill : ∀ x : G, exp • x = 0
  pairing : G →+ G →+ ZMod exp
  alt : ∀ x : G, pairing x x = 0
  nondeg : ∀ x : G, (∀ y : G, pairing x y = 0) → x = 0
  two_torsion_card :
    letI := Classical.propDecidable
    Fintype.card {x : G // 2 • x = 0} = 2 ^ s

/-- **Bridge 3a (Poonen–Stoll parity)**: Any finite abelian group admitting a nondegenerate
alternating pairing has even `𝔽₂`-dimension on its 2-torsion subgroup. -/
theorem even_two_rank_of_alternating_pairing {s : ℕ} (P : FiniteAlternatingGroup s) :
    Even s := by
  classical
  let _ := P.group
  let _ := P.fintype
  have hPS := (Conjectures.Erdos.Ms24AllgenusPoonenStollAlternatingParityAndRootNumber).1
    P.G P.exp P.exp_pos P.exp_kill P.pairing P.alt P.nondeg
  obtain ⟨d, hd⟩ := hPS.2.2
  have hcard : 2 ^ s = 2 ^ (2 * d) := by
    calc
      2 ^ s = Fintype.card {x : P.G // 2 • x = 0} := P.two_torsion_card.symm
      _ = 4 ^ d := hd
      _ = (2 ^ 2) ^ d := by norm_num
      _ = 2 ^ (2 * d) := by rw [← pow_mul]
  have hs : s = 2 * d := Nat.pow_right_injective (by norm_num : 1 < 2) hcard
  exact ⟨d, by omega⟩

/-- **Bridge 3b**: Discharges `Even (A.sha (signed a q))` in `AllGenusPrimeTwist.Twist.rank_one`
directly from a finite alternating Cassels–Tate pairing on `Ш[2^∞]`. -/
theorem rank_one_of_alternating_sha {m g N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (A : Twist.Arithmetic M N p) (a : Tag m) (q : ℕ) (hq : inClass N p a q)
    (hsel : Module.finrank Block.F (A.sel a q) = 2 * g + 1)
    (ct : FiniteAlternatingGroup (A.sha (signed a q))) :
    A.rank (signed a q) = 1 ∧ A.sha (signed a q) = 0 :=
  Twist.rank_one A a q hq hsel (even_two_rank_of_alternating_pairing ct)

/-- **Bridge 3c**: `AllGenusPrimeTwist.all_genus_prime_twist` with `Even (sha)` discharged
by a Poonen–Stoll alternating pairing on finite `Ш[2^∞]`. -/
theorem all_genus_prime_twist_of_alternating_sha {m g N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (L : ∀ a : Tag m, ℕ → Localization.Chart M a)
    (iso : ∀ a q, inClass N p a q → Localization.Isotropic (L a q))
    (ram : ∀ a q, inClass N p a q → Localization.Ramified (L a q))
    (rank sha : ℤ → ℕ)
    (kummer : ∀ a q, inClass N p a q →
      Module.finrank Block.F (Localization.kernel (L a q)) =
        2 * g + rank (signed a q) + sha (signed a q))
    (ct : ∀ a q, inClass N p a q → FiniteAlternatingGroup (sha (signed a q)))
    (r : ℕ) (hr : r ≤ 1) (hc : certified M r) :
    ∃ a : Tag m,
      (∀ q, inClass N p a q → Module.finrank Block.F (Localization.kernel (L a q)) = 2 * g + r ∧
        rank (signed a q) = r ∧ sha (signed a q) = 0) ∧
      ∀ X : ℕ, 1 ≤ N → 2 ≤ X →
        576 * (4 : ℝ) ^ m * Window.height N X ^ 4 ≤ (X : ℝ) → Window.Chebotarev N p X →
        (X : ℝ) / (8 * 2 ^ m * Real.log (2 * (X : ℝ))) ≤ (Window.interval N p a X).card := by
  obtain ⟨a, hall, hshort⟩ := all_genus_prime_twist L iso ram rank sha kummer r hr hc
  refine ⟨a, fun q hq => ?_, hshort⟩
  obtain ⟨hsel, hrank⟩ := hall q hq
  obtain ⟨hrk, hsha⟩ := hrank (fun _ => even_two_rank_of_alternating_pairing (ct a q hq))
  exact ⟨hsel, hrk, hsha⟩

/-- **Bridge 3d**: `AllGenusPrimeTwist.marked_family` with `Even (A.sha)` discharged
by a Poonen–Stoll alternating pairing. -/
theorem marked_family_of_alternating_sha {m g k N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (A : Twist.Arithmetic M N p) (C : Construction.Simple M k)
    (flip : ∀ a, ∃ b i, Block.Exchange (matrix M a) (matrix M b) i)
    (ct : ∀ a q, inClass N p a q → FiniteAlternatingGroup (A.sha (signed a q)))
    (r : ℕ) (hr : r ≤ 1) :
    ∃ a : Tag m,
      (∀ q, inClass N p a q → Module.finrank Block.F (A.sel a q) = 2 * g + r ∧
        A.rank (signed a q) = r ∧ A.sha (signed a q) = 0) ∧
      ∀ X : ℕ, 1 ≤ N → 2 ≤ X →
        576 * (4 : ℝ) ^ m * Window.height N X ^ 4 ≤ (X : ℝ) → Window.Chebotarev N p X →
        (X : ℝ) / (8 * 2 ^ m * Real.log (2 * (X : ℝ))) ≤ (Window.interval N p a X).card := by
  obtain ⟨a, hall, hshort⟩ := marked_family A C flip r hr
  refine ⟨a, fun q hq => ?_, hshort⟩
  obtain ⟨hsel, hrank⟩ := hall q hq
  obtain ⟨hrk, hsha⟩ := hrank (fun _ => even_two_rank_of_alternating_pairing (ct a q hq))
  exact ⟨hsel, hrk, hsha⟩

/-- Eq. (10) global root-number twist factor from Manuscript 24 §6.1. -/
def eq10RootNumber {m : ℕ} (g : ℕ) (p : Fin m → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (wPos wNeg : ℤ) (a2Pos a2Neg : ℕ) (a : Fin m → ℕ) (σ : Bool) (q : ℕ) : ℤ :=
  let flipF : Bool := xor σ (q % 4 = 3)
  let wF : ℤ := if flipF then wNeg else wPos
  let a2F : ℕ := if flipF then a2Neg else a2Pos
  let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
  let qstar : ℤ := δ * (q : ℤ)
  let chi2 : ℤ := if q % 8 = 3 ∨ q % 8 = 5 then -1 else 1
  wF * chi2 ^ a2F *
    Finset.univ.prod (fun i : Fin m => (@legendreSym (p i) ⟨hp i⟩ qstar) ^ (a i)) *
    δ ^ g

/-- **Bridge 3e**: Quadratic Gauss sum square and normalized genus-`g` root factor `δ^g`. -/
theorem gauss_sum_root_factor (q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2) (g : ℕ) :
    let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
    let G : ℂ := Finset.univ.sum (fun a : ZMod q =>
      ((@legendreSym q _ (a.val : ℤ) : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ)))
    G ^ 2 = ((δ * (q : ℤ) : ℤ) : ℂ) ∧
    (G / (Real.sqrt (q : ℝ) : ℂ)) ^ (2 * g) = (δ : ℂ) ^ g := by
  have h := (Conjectures.Erdos.Ms24AllgenusPoonenStollAlternatingParityAndRootNumber).2.1 q hq
  exact ⟨h.1, h.2 g⟩

/-- **Bridge 3f**: Reversing the real sign via `Local.reverseSign` while keeping the signed
finite tag multiplies the Eq. (10) root number by `(-1)^g`, matching `Local.sign_change`. -/
theorem root_number_reverseSign_flip {g m N : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (hd : Finset.univ.prod p ∣ N)
    (wPos wNeg : ℤ) (hwP : wPos = 1 ∨ wPos = -1) (hwN : wNeg = 1 ∨ wNeg = -1)
    (a2Pos a2Neg : ℕ) (expOdd : Fin m → ℕ)
    (a : Tag m) (q₁ q₂ : ℕ)
    (hq₁ : inClass N p a q₁) (hq₂ : inClass N p (reverseSign a) q₂) :
    eq10RootNumber g p hp wPos wNeg a2Pos a2Neg expOdd (reverseSign a).branch.1 q₂ =
      (-1 : ℤ) ^ g * eq10RootNumber g p hp wPos wNeg a2Pos a2Neg expOdd a.branch.1 q₁ := by
  have hlaw := (Conjectures.Erdos.Ms24AllgenusPoonenStollAlternatingParityAndRootNumber).2.2
    g m p hp ho hi wPos wNeg hwP hwN a2Pos a2Neg expOdd
  have hne : ∀ q, inClass N p a q ∨ inClass N p (reverseSign a) q →
      q ≠ 2 ∧ ∀ i : Fin m, q ≠ p i := by
    intro q hq
    have hcop : Nat.Coprime q (2 * N) := hq.elim (fun h => h.2.1) (fun h => h.2.1)
    have hpr : q.Prime := hq.elim (fun h => h.1) (fun h => h.1)
    refine ⟨?_, ?_⟩
    · intro h2; subst h2
      have hdiv : 2 ∣ Nat.gcd 2 (2 * N) := Nat.dvd_gcd dvd_rfl (dvd_mul_right 2 N)
      rw [hcop.gcd_eq_one] at hdiv
      exact Nat.Prime.not_dvd_one Nat.prime_two hdiv
    · intro i hpi; subst hpi
      have hdivN : p i ∣ N := dvd_trans (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hd
      have hdiv : p i ∣ Nat.gcd (p i) (2 * N) := Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hdivN 2)
      rw [hcop.gcd_eq_one] at hdiv
      exact hpr.not_dvd_one hdiv
  obtain ⟨hq1_ne2, hq1_nep⟩ := hne q₁ (Or.inl hq₁)
  obtain ⟨hq2_ne2, hq2_nep⟩ := hne q₂ (Or.inr hq₂)
  have hd1 : (if a.branch.1 then (-1 : ℤ) else 1) * (q₁ : ℤ) = signed a q₁ := by
    unfold signed; cases a.branch.1 <;> simp
  have hd2 : (if (reverseSign a).branch.1 then (-1 : ℤ) else 1) * (q₂ : ℤ) =
      signed (reverseSign a) q₂ := by
    unfold signed; cases (reverseSign a).branch.1 <;> simp
  have hmod8 : (((if a.branch.1 then (-1 : ℤ) else 1) * (q₁ : ℤ) : ℤ) : ZMod 8) =
      (((if (reverseSign a).branch.1 then (-1 : ℤ) else 1) * (q₂ : ℤ) : ℤ) : ZMod 8) := by
    rw [hd1, hd2, ZMod.intCast_eq_intCast_iff, Int.ModEq]
    change signed a q₁ % 8 = signed (reverseSign a) q₂ % 8
    rw [hq₁.2.2.1, hq₂.2.2.1]
    rfl
  have hleg : ∀ i : Fin m,
      @legendreSym (p i) ⟨hp i⟩ ((if a.branch.1 then (-1 : ℤ) else 1) * (q₁ : ℤ)) =
      @legendreSym (p i) ⟨hp i⟩
        ((if (reverseSign a).branch.1 then (-1 : ℤ) else 1) * (q₂ : ℤ)) := by
    intro i
    let _ : Fact (Nat.Prime (p i)) := ⟨hp i⟩
    rw [hd1, hd2]
    have hz1 : ((signed a q₁ : ℤ) : ZMod (p i)) ≠ 0 := by
      have hq1z : ((q₁ : ℕ) : ZMod (p i)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdiv
        exact hq1_nep i ((Nat.prime_dvd_prime_iff_eq (hp i) hq₁.1).mp hdiv).symm
      unfold signed
      cases a.branch.1 <;> simpa using hq1z
    have hz2 : ((signed (reverseSign a) q₂ : ℤ) : ZMod (p i)) ≠ 0 := by
      have hq2z : ((q₂ : ℕ) : ZMod (p i)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdiv
        exact hq2_nep i ((Nat.prime_dvd_prime_iff_eq (hp i) hq₂.1).mp hdiv).symm
      unfold signed
      cases (reverseSign a).branch.1 <;> simpa using hq2z
    have hiff : IsSquare ((signed a q₁ : ℤ) : ZMod (p i)) ↔
        IsSquare ((signed (reverseSign a) q₂ : ℤ) : ZMod (p i)) := by
      have h1 := hq₁.2.2.2 i
      have h2 := hq₂.2.2.2 i
      change i ∈ a.flips ↔ ¬ IsSquare ((signed (reverseSign a) q₂ : ℤ) : ZMod (p i)) at h2
      tauto
    by_cases hsq : IsSquare ((signed a q₁ : ℤ) : ZMod (p i))
    · have hsq2 := hiff.mp hsq
      rw [(legendreSym.eq_one_iff (p i) hz1).mpr hsq,
          (legendreSym.eq_one_iff (p i) hz2).mpr hsq2]
    · have hsq2 : ¬ IsSquare ((signed (reverseSign a) q₂ : ℤ) : ZMod (p i)) :=
        fun h => hsq (hiff.mpr h)
      rw [(legendreSym.eq_neg_one_iff (p i)).mpr hsq,
          (legendreSym.eq_neg_one_iff (p i)).mpr hsq2]
  have hres := hlaw.2.1 a.branch.1 (reverseSign a).branch.1 q₁ q₂
    hq₁.1 hq1_ne2 hq1_nep hq₂.1 hq2_ne2 hq2_nep rfl (by convert hmod8) (fun i => by convert hleg i)
  have hwt : ∀ (σ : Bool) (q : ℕ),
      eq10RootNumber g p hp wPos wNeg a2Pos a2Neg expOdd σ q =
        (letI := Classical.propDecidable
         let flipF : Bool := xor σ (q % 4 = 3)
         let wF : ℤ := if flipF then wNeg else wPos
         let a2F : ℕ := if flipF then a2Neg else a2Pos
         let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
         let qstar : ℤ := δ * (q : ℤ)
         let chi2 : ℤ := if q % 8 = 3 ∨ q % 8 = 5 then -1 else 1
         wF * chi2 ^ a2F *
           Finset.univ.prod (fun i : Fin m => (@legendreSym (p i) ⟨hp i⟩ qstar) ^ (expOdd i)) *
           δ ^ g) := by
    intro σ q
    unfold eq10RootNumber
    dsimp only
    by_cases h4 : q % 4 = 3 <;> by_cases h8 : q % 8 = 3 ∨ q % 8 = 5 <;> cases σ <;> simp [h4, h8]
  rw [hwt (reverseSign a).branch.1 q₂, hwt a.branch.1 q₁]
  exact hres

/-! ### Bridge 4a: Actual `ℝ`/`ℚ_[2]`/`ℚ_[p]` conic isotropy = `AllGenusPrimeTwist.Symbols.Hilbert` -/

/-- Rational generator attached to each slot `{-1, 2, p_i}`. -/
def slotToRat {ι : Type} (p : ι → ℕ) : Slot ι → ℚ
  | none => -1
  | some none => 2
  | some (some i) => (p i : ℚ)

/-- Real Hilbert symbol bit defined directly via actual conic isotropy over `ℝ`. -/
def hilbReal (a b : ℚ) : Symbols.F := by
  classical
  exact if ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 = z ^ 2 then 0 else 1

/-- `p`-adic Hilbert symbol bit defined directly via actual conic isotropy over `Padic p`. -/
def hilbPadic (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚ) : Symbols.F := by
  classical
  exact if ∃ x y z : Padic p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : Padic p) * x ^ 2 + (b : Padic p) * y ^ 2 = z ^ 2 then 0 else 1

/-- Actual conic-isotropy Hilbert symbol on `Symbols.Slot ι`. -/
def hilbAtSlot {ι : Type} (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) :
    Slot ι → Slot ι → Slot ι → Symbols.F
  | none, a, b => hilbReal (slotToRat p a) (slotToRat p b)
  | some none, a, b => @hilbPadic 2 ⟨Nat.prime_two⟩ (slotToRat p a) (slotToRat p b)
  | some (some i), a, b => @hilbPadic (p i) ⟨hp i⟩ (slotToRat p a) (slotToRat p b)

private lemma slotToRat_ne_zero {ι : Type} (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (s : Slot ι) : slotToRat p s ≠ 0 := by
  rcases s with _ | (_ | i)
  · norm_num [slotToRat]
  · norm_num [slotToRat]
  · exact Nat.cast_ne_zero.mpr (hp i).ne_zero

private lemma hilbReal_eq_zero_of_pos_left {a b : ℚ} (ha : 0 < (a : ℝ)) :
    hilbReal a b = 0 := by
  classical
  unfold hilbReal
  exact ite_eq_left_iff.mpr fun h => False.elim <| h
    ⟨1, 0, Real.sqrt (a : ℝ), Or.inl one_ne_zero, by simp [Real.sq_sqrt ha.le]⟩

private lemma hilbReal_eq_zero_of_pos_right {a b : ℚ} (hb : 0 < (b : ℝ)) :
    hilbReal a b = 0 := by
  classical
  unfold hilbReal
  exact ite_eq_left_iff.mpr fun h => False.elim <| h
    ⟨0, 1, Real.sqrt (b : ℝ), Or.inr (Or.inl one_ne_zero), by simp [Real.sq_sqrt hb.le]⟩

private lemma hilbReal_eq_neg_mul {ι : Type} (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (a b : Slot ι) :
    hilbReal (slotToRat p a) (slotToRat p b) = negative a * negative b := by
  classical
  have hpos : ∀ s : Slot ι, s ≠ none → 0 < (slotToRat p s : ℝ) := by
    intro s hs
    rcases s with _ | (_ | i)
    · exact absurd rfl hs
    · norm_num [slotToRat]
    · simp only [slotToRat, Rat.cast_natCast]
      exact_mod_cast (hp i).pos
  rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j)
  · simp only [hilbReal, slotToRat, Rat.cast_neg, Rat.cast_one, negative, mul_one]
    exact ite_eq_right_iff.mpr fun ⟨x, y, z, hne, heq⟩ => by
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      rcases hne with h | h | h <;> contradiction
  · simpa [negative] using hilbReal_eq_zero_of_pos_right (a := slotToRat p none) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_right (a := slotToRat p none) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_left (b := slotToRat p none) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_left (b := slotToRat p (some none)) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_left (b := slotToRat p (some (some j))) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_left (b := slotToRat p none) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_left (b := slotToRat p (some none)) (hpos _ (by simp))
  · simpa [negative] using hilbReal_eq_zero_of_pos_left (b := slotToRat p (some (some j))) (hpos _ (by simp))

private lemma padic_norm_int_eq_one_of_not_dvd (p : ℕ) [Fact (Nat.Prime p)] (n : ℤ)
    (hnd : ¬ (p : ℤ) ∣ n) : ‖(n : Padic p)‖ = 1 := by
  have hle : ‖(n : Padic p)‖ ≤ 1 := Padic.norm_int_le_one n
  have hnotlt : ¬ ‖(n : Padic p)‖ < 1 := mt Padic.norm_intCast_lt_one_iff.mp hnd
  linarith

private lemma padic_val_eq_zero_of_norm_one (p : ℕ) [Fact (Nat.Prime p)] {x : Padic p}
    (hx : ‖x‖ = 1) : Padic.valuation x = 0 := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hnorm : ‖x‖ = (p : ℝ) ^ (-Padic.valuation x) := Padic.norm_eq_zpow_neg_valuation hx0
  rw [hx] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have h0 : (p : ℝ) ^ (0 : ℤ) = (p : ℝ) ^ (-Padic.valuation x) := by simpa using hnorm
  have hinj : (0 : ℤ) = -Padic.valuation x := (zpow_right_injective₀ (by linarith) (by linarith)) h0
  omega

private lemma isSquare_padic2_of_mod8_one (n : ℤ) (h : n % 8 = 1) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsSquare (n : Padic 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : (8 : ℤ) ∣ (n - 1) := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hdiv2 : (8 : PadicInt 2) ∣ ((n : PadicInt 2) - 1) := by
    refine ⟨(k : PadicInt 2), ?_⟩
    have hk' : (n : PadicInt 2) - 1 = ((n - 1 : ℤ) : PadicInt 2) := by push_cast; rfl
    rw [hk', hk]
    push_cast
    rfl
  have hsq : IsSquare (n : PadicInt 2) :=
    (Conjectures.Erdos.Ms24AllgenusPadicHilbertSymbolAndTateDuality).2.1.1 (n : PadicInt 2) hdiv2
  simpa using hsq.map PadicInt.Coe.ringHom

private lemma not_isSquare_padic2_of_mod8_ne_one (n : ℤ) (hodd : n % 2 = 1) (hne : n % 8 ≠ 1) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsSquare (n : Padic 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨y, hy⟩
  have hnd2 : ¬ (2 : ℤ) ∣ n := by omega
  have hn1 : ‖(n : Padic 2)‖ = 1 := padic_norm_int_eq_one_of_not_dvd 2 n hnd2
  have hy2 : ‖y‖ * ‖y‖ = 1 := by rw [← norm_mul, ← hy, hn1]
  have hyle : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
  let y0 : PadicInt 2 := ⟨y, hyle⟩
  have heq : (n : PadicInt 2) = y0 * y0 := by
    apply Subtype.ext
    rw [PadicInt.coe_mul]
    exact hy
  have hmod := congrArg (PadicInt.toZModPow 3) heq
  rw [map_mul, map_intCast] at hmod
  have hsq8 : ∀ r : ZMod (2 ^ 3), r * r = 0 ∨ r * r = 1 ∨ r * r = 4 := by decide
  have hne0 : (n : ZMod (2 ^ 3)) ≠ 0 := by
    intro h0
    have hd : (8 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 8).mp h0
    omega
  have hne1 : (n : ZMod (2 ^ 3)) ≠ 1 := by
    intro h1
    have hd : (8 : ℤ) ∣ (n - 1) := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 n 8).mp
      (by simpa using h1.symm)
    omega
  have hne4 : (n : ZMod (2 ^ 3)) ≠ 4 := by
    intro h4
    have hd : (8 : ℤ) ∣ (n - 4) := (ZMod.intCast_eq_intCast_iff_dvd_sub 4 n 8).mp
      (by simpa using h4.symm)
    omega
  rcases hsq8 (PadicInt.toZModPow 3 y0) with h0 | h1 | h4
  · exact hne0 (hmod.trans h0)
  · exact hne1 (hmod.trans h1)
  · exact hne4 (hmod.trans h4)

private lemma padic2_coord_of_odd_prime (q : ℕ) (hodd : q % 2 = 1) :
    letI := Classical.propDecidable
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let u2 : Padic 2 → Padic 2 := fun x => x * (2 : Padic 2) ^ (-Padic.valuation x)
    let a2 : Padic 2 → ZMod 2 := fun x =>
      if IsSquare (u2 x) ∨ IsSquare ((5 : Padic 2) * u2 x) then 0 else 1
    let b2 : Padic 2 → ZMod 2 := fun x =>
      if IsSquare (u2 x) ∨ IsSquare (-(u2 x)) then 0 else 1
    let c2 : Padic 2 → ZMod 2 := fun x => (Padic.valuation x : ZMod 2)
    (a2 (q : Padic 2), b2 (q : Padic 2), c2 (q : Padic 2)) = (sign q, five q, 0) := by
  dsimp only
  have hnd2 : ¬ (2 : ℤ) ∣ (q : ℤ) := by omega
  have hv : Padic.valuation (q : Padic 2) = 0 := by
    have h1 := padic_norm_int_eq_one_of_not_dvd 2 (q : ℤ) hnd2
    exact padic_val_eq_zero_of_norm_one 2 (by simpa using h1)
  have hu : (q : Padic 2) * (2 : Padic 2) ^ (-Padic.valuation (q : Padic 2)) = (q : Padic 2) := by
    rw [hv, neg_zero, zpow_zero, mul_one]
  have hqZ : (q : Padic 2) = ((q : ℤ) : Padic 2) := by push_cast; rfl
  have h5q : (5 : Padic 2) * (q : Padic 2) = ((5 * (q : ℤ) : ℤ) : Padic 2) := by push_cast; rfl
  have hnq : -(q : Padic 2) = ((-(q : ℤ) : ℤ) : Padic 2) := by push_cast; rfl
  have hc : (Padic.valuation (q : Padic 2) : ZMod 2) = 0 := by rw [hv]; rfl
  have hm : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases hm with h | h | h | h
  · have hs1 : IsSquare (q : Padic 2) := hqZ ▸ isSquare_padic2_of_mod8_one (q : ℤ) (by omega)
    have h4 : q % 4 = 1 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ hc)
    · dsimp only; rw [show sign q = 0 by simp [sign, h4]]
      split_ifs with h_if
      · rfl
      · exact False.elim (h_if (Or.inl (by rw [hu]; exact hs1)))
    · dsimp only; rw [show five q = 0 by simp [five, h]]
      split_ifs with h_if
      · rfl
      · exact False.elim (h_if (Or.inl (by rw [hu]; exact hs1)))
  · have hn1 : ¬ IsSquare (q : Padic 2) :=
      hqZ ▸ not_isSquare_padic2_of_mod8_ne_one (q : ℤ) (by omega) (by omega)
    have hn5 : ¬ IsSquare ((5 : Padic 2) * (q : Padic 2)) :=
      h5q ▸ not_isSquare_padic2_of_mod8_ne_one (5 * (q : ℤ)) (by omega) (by omega)
    have hnn : ¬ IsSquare (-(q : Padic 2)) :=
      hnq ▸ not_isSquare_padic2_of_mod8_ne_one (-(q : ℤ)) (by omega) (by omega)
    have h4 : q % 4 = 3 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ hc)
    · dsimp only; rw [show sign q = 1 by simp [sign, h4]]
      split_ifs with h_if
      · rw [hu] at h_if; tauto
      · rfl
    · dsimp only; rw [show five q = 1 by simp [five, h]]
      split_ifs with h_if
      · rw [hu] at h_if; tauto
      · rfl
  · have hn1 : ¬ IsSquare (q : Padic 2) :=
      hqZ ▸ not_isSquare_padic2_of_mod8_ne_one (q : ℤ) (by omega) (by omega)
    have hs5 : IsSquare ((5 : Padic 2) * (q : Padic 2)) :=
      h5q ▸ isSquare_padic2_of_mod8_one (5 * (q : ℤ)) (by omega)
    have hnn : ¬ IsSquare (-(q : Padic 2)) :=
      hnq ▸ not_isSquare_padic2_of_mod8_ne_one (-(q : ℤ)) (by omega) (by omega)
    have h4 : q % 4 = 1 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ hc)
    · dsimp only; rw [show sign q = 0 by simp [sign, h4]]
      split_ifs with h_if
      · rfl
      · exact False.elim (h_if (Or.inr (by rw [hu]; exact hs5)))
    · dsimp only; rw [show five q = 1 by simp [five, h]]
      split_ifs with h_if
      · rw [hu] at h_if; tauto
      · rfl
  · have hn1 : ¬ IsSquare (q : Padic 2) :=
      hqZ ▸ not_isSquare_padic2_of_mod8_ne_one (q : ℤ) (by omega) (by omega)
    have hn5 : ¬ IsSquare ((5 : Padic 2) * (q : Padic 2)) :=
      h5q ▸ not_isSquare_padic2_of_mod8_ne_one (5 * (q : ℤ)) (by omega) (by omega)
    have hsn : IsSquare (-(q : Padic 2)) :=
      hnq ▸ isSquare_padic2_of_mod8_one (-(q : ℤ)) (by omega)
    have h4 : q % 4 = 3 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ hc)
    · dsimp only; rw [show sign q = 1 by simp [sign, h4]]
      split_ifs with h_if
      · rw [hu] at h_if; tauto
      · rfl
    · dsimp only; rw [show five q = 0 by simp [five, h]]
      split_ifs with h_if
      · rfl
      · exact False.elim (h_if (Or.inr (by rw [hu]; exact hsn)))

/-- **Bridge 4a**: Every entry of `AllGenusPrimeTwist.Symbols.Hilbert p v a b` equals the
actual local conic-isotropy Hilbert symbol over `ℝ`, `Padic 2`, or `Padic (p i)`, and
satisfies global reciprocity across `Slot ι`. -/
theorem symbols_hilbert_eq_conic_isotropy {ι : Type} [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (v a b : Slot ι) :
    Hilbert p v a b = hilbAtSlot p hp v a b := by
  classical
  have hT4 := Conjectures.Erdos.Ms24AllgenusPadicHilbertSymbolAndTateDuality
  rcases v with _ | (_ | i)
  · exact (hilbReal_eq_neg_mul p hp a b).symm
  · -- Dyadic place p = 2
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let u2 : Padic 2 → Padic 2 := fun x => x * (2 : Padic 2) ^ (-Padic.valuation x)
    let a2 : Padic 2 → ZMod 2 := fun x =>
      if IsSquare (u2 x) ∨ IsSquare ((5 : Padic 2) * u2 x) then 0 else 1
    let b2 : Padic 2 → ZMod 2 := fun x =>
      if IsSquare (u2 x) ∨ IsSquare (-(u2 x)) then 0 else 1
    let c2 : Padic 2 → ZMod 2 := fun x => (Padic.valuation x : ZMod 2)
    have hcoord : ∀ s : Slot ι,
        (a2 (slotToRat p s : Padic 2), b2 (slotToRat p s : Padic 2), c2 (slotToRat p s : Padic 2)) =
          dyad p s := by
      intro s
      rcases s with _ | (_ | k)
      · have hv : Padic.valuation (-1 : Padic 2) = 0 :=
          padic_val_eq_zero_of_norm_one 2 (by simp)
        have hu : u2 (-1 : Padic 2) = (-1 : Padic 2) := by
          dsimp only [u2]; rw [hv, neg_zero, zpow_zero, mul_one]
        have hn1 : ¬ IsSquare (-1 : Padic 2) :=
          not_isSquare_padic2_of_mod8_ne_one (-1) (by omega) (by omega)
        have hn5 : ¬ IsSquare ((5 : Padic 2) * (-1 : Padic 2)) := by
          have h5 : (5 : Padic 2) * (-1 : Padic 2) = ((-5 : ℤ) : Padic 2) := by norm_num
          rw [h5]
          exact not_isSquare_padic2_of_mod8_ne_one (-5) (by omega) (by omega)
        have hpos1 : IsSquare (-(-1 : Padic 2)) := by
          rw [neg_neg]; exact IsSquare.one
        have ha : a2 (-1 : Padic 2) = 1 := by
          dsimp only [a2]; rw [hu]; exact ite_eq_right_iff.mpr (by tauto)
        have hb : b2 (-1 : Padic 2) = 0 := by
          dsimp only [b2]; rw [hu]; exact ite_eq_left_iff.mpr fun h => False.elim (h (Or.inr hpos1))
        have hc : c2 (-1 : Padic 2) = 0 := by dsimp only [c2]; rw [hv]; rfl
        simp only [slotToRat, Rat.cast_neg, Rat.cast_one, dyad, ha, hb, hc]
      · have hv : Padic.valuation (2 : Padic 2) = 1 := Padic.valuation_p
        have hu : u2 (2 : Padic 2) = 1 := by
          dsimp only [u2]; rw [hv, zpow_neg_one, mul_inv_cancel₀ (by norm_num)]
        have ha : a2 (2 : Padic 2) = 0 := by
          dsimp only [a2]; rw [hu]
          exact ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl IsSquare.one))
        have hb : b2 (2 : Padic 2) = 0 := by
          dsimp only [b2]; rw [hu]
          exact ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl IsSquare.one))
        have hc : c2 (2 : Padic 2) = 1 := by dsimp only [c2]; rw [hv]; rfl
        simp only [slotToRat, Rat.cast_ofNat, dyad, ha, hb, hc]
      · have hodd_k : p k % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (hp k)).mpr (ho k)
        dsimp only [slotToRat, dyad, a2, b2, c2, u2]
        rw [Rat.cast_natCast]
        convert padic2_coord_of_odd_prime (p k) hodd_k
    have ha0 : (slotToRat p a : Padic 2) ≠ 0 := by exact_mod_cast slotToRat_ne_zero p hp a
    have hb0 : (slotToRat p b : Padic 2) ≠ 0 := by exact_mod_cast slotToRat_ne_zero p hp b
    have hiso : (∃ x y z : Padic 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (slotToRat p a : Padic 2) * x ^ 2 + (slotToRat p b : Padic 2) * y ^ 2 = z ^ 2) ↔
        a2 (slotToRat p a : Padic 2) * a2 (slotToRat p b : Padic 2) +
        b2 (slotToRat p a : Padic 2) * c2 (slotToRat p b : Padic 2) +
        c2 (slotToRat p a : Padic 2) * b2 (slotToRat p b : Padic 2) = 0 := by
      have hraw := hT4.2.1.2.2.2.2 (slotToRat p a : Padic 2) (slotToRat p b : Padic 2)
      refine ⟨fun h => ?_, fun h => (hraw.mpr (by dsimp only [a2, b2, c2, u2] at h; convert h)) ha0 hb0⟩
      dsimp only [a2, b2, c2, u2]
      convert hraw.mp (fun _ _ => h)
    have hca := hcoord a
    have hcb := hcoord b
    have hpair : a2 (slotToRat p a : Padic 2) * a2 (slotToRat p b : Padic 2) +
        b2 (slotToRat p a : Padic 2) * c2 (slotToRat p b : Padic 2) +
        c2 (slotToRat p a : Padic 2) * b2 (slotToRat p b : Padic 2) =
        dyadicPair (dyad p a) (dyad p b) := by
      rw [← hca, ← hcb]; rfl
    simp only [Hilbert, hilbAtSlot, hilbPadic]
    rw [ite_congr (propext hiso) (fun _ => rfl) (fun _ => rfl), hpair]
    generalize dyadicPair (dyad p a) (dyad p b) = z
    have hz : z = 0 ∨ z = 1 := by fin_cases z <;> first | left; rfl | right; rfl
    rcases hz with rfl | rfl <;> simp
  · -- Odd prime place p i
    let _ : Fact (Nat.Prime (p i)) := ⟨hp i⟩
    have hodd := hT4.1 (p i) (ho i)
    let uBit : Padic (p i) → ZMod 2 := fun x =>
      if IsSquare (x * (p i : Padic (p i)) ^ (-Padic.valuation x)) then 0 else 1
    let vBit : Padic (p i) → ZMod 2 := fun x => (Padic.valuation x : ZMod 2)
    have hcoord : ∀ s : Slot ι,
        uBit (slotToRat p s : Padic (p i)) = unit p i s ∧
        vBit (slotToRat p s : Padic (p i)) = val i s := by
      have hunitInt : ∀ n : ℤ, ¬ ((p i : ℤ) ∣ n) →
          uBit (n : Padic (p i)) = bit (p i) (n : ZMod (p i)) ∧
          vBit (n : Padic (p i)) = 0 := by
        intro n hnd
        have hn1 : ‖(n : Padic (p i))‖ = 1 := padic_norm_int_eq_one_of_not_dvd (p i) n hnd
        have hv : Padic.valuation (n : Padic (p i)) = 0 := padic_val_eq_zero_of_norm_one (p i) hn1
        have hu : IsUnit (n : PadicInt (p i)) := PadicInt.isUnit_iff.mpr (by
          rw [PadicInt.norm_intCast_eq_padic_norm]; exact hn1)
        obtain ⟨u, hu_eq⟩ := hu
        have hsq := hodd.2.1 u
        have hval : (u.val : Padic (p i)) = (n : Padic (p i)) := by rw [hu_eq]; rfl
        have hzm : PadicInt.toZMod u.val = (n : ZMod (p i)) := by rw [hu_eq, map_intCast]
        rw [hval, hzm] at hsq
        refine ⟨?_, by simp [vBit, hv]⟩
        simp only [uBit, hv, neg_zero, zpow_zero, mul_one, bit, hsq]
        convert rfl
      intro s
      rcases s with _ | (_ | j)
      · have hnd : ¬ ((p i : ℤ) ∣ -1) := by
          intro h; exact (hp i).not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h))
        simpa [slotToRat, unit, val] using hunitInt (-1) hnd
      · have hnd : ¬ ((p i : ℤ) ∣ 2) := by
          intro h
          have h2 : p i ∣ 2 := Int.natCast_dvd_natCast.mp h
          exact ho i ((Nat.prime_dvd_prime_iff_eq (hp i) Nat.prime_two).mp h2)
        simpa [slotToRat, unit, val] using hunitInt 2 hnd
      · by_cases hij : i = j
        · subst hij
          have hv : Padic.valuation ((p i : ℕ) : Padic (p i)) = 1 := Padic.valuation_p
          have hsq1 : IsSquare (((p i : ℕ) : Padic (p i)) *
              (p i : Padic (p i)) ^ (-Padic.valuation ((p i : ℕ) : Padic (p i)))) := by
            have hp0 : ((p i : ℕ) : Padic (p i)) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
            rw [hv, zpow_neg_one, mul_inv_cancel₀ hp0]
            exact IsSquare.one
          have hsq0 : IsSquare ((p i : ℕ) : ZMod (p i)) := by
            rw [ZMod.natCast_self]; exact IsSquare.zero
          refine ⟨?_, ?_⟩
          · simp only [slotToRat, Rat.cast_natCast, uBit, unit, bit, hsq1, hsq0, ↓reduceIte]
          · simp only [slotToRat, Rat.cast_natCast, vBit, val, hv, ↓reduceIte]; rfl
        · have hnd : ¬ ((p i : ℤ) ∣ (p j : ℤ)) := by
            intro h
            have hdvd : p i ∣ p j := Int.natCast_dvd_natCast.mp h
            exact hij (hi ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hdvd))
          simpa [slotToRat, unit, val, hij] using hunitInt (p j : ℤ) hnd
    have heps : (((p i - 1) / 2 : ℕ) : ZMod 2) = sign (p i) := by
      have hodd_i := (Nat.Prime.mod_two_eq_one_iff_ne_two (hp i)).mpr (ho i)
      by_cases h4 : p i % 4 = 3
      · have h2 : ((p i - 1) / 2) % 2 = 1 := by omega
        simp only [sign, h4, ↓reduceIte]
        rw [← ZMod.natCast_mod, h2]; rfl
      · have h2 : ((p i - 1) / 2) % 2 = 0 := by omega
        simp only [sign, h4, ↓reduceIte]
        rw [← ZMod.natCast_mod, h2]; rfl
    have ha0 : (slotToRat p a : Padic (p i)) ≠ 0 := by exact_mod_cast slotToRat_ne_zero p hp a
    have hb0 : (slotToRat p b : Padic (p i)) ≠ 0 := by exact_mod_cast slotToRat_ne_zero p hp b
    have hiso : (∃ x y z : Padic (p i), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (slotToRat p a : Padic (p i)) * x ^ 2 + (slotToRat p b : Padic (p i)) * y ^ 2 = z ^ 2) ↔
        uBit (slotToRat p a : Padic (p i)) * vBit (slotToRat p b : Padic (p i)) +
        vBit (slotToRat p a : Padic (p i)) * uBit (slotToRat p b : Padic (p i)) +
        (((p i - 1) / 2 : ℕ) : ZMod 2) * vBit (slotToRat p a : Padic (p i)) *
          vBit (slotToRat p b : Padic (p i)) = 0 := by
      have hraw := hodd.2.2.2.2.2 (slotToRat p a : Padic (p i)) (slotToRat p b : Padic (p i))
      simpa only [ha0, hb0, ne_eq, not_false_eq_true, forall_true_left] using hraw
    obtain ⟨hua, hva⟩ := hcoord a
    obtain ⟨hub, hvb⟩ := hcoord b
    have hformula : uBit (slotToRat p a : Padic (p i)) * vBit (slotToRat p b : Padic (p i)) +
        vBit (slotToRat p a : Padic (p i)) * uBit (slotToRat p b : Padic (p i)) +
        (((p i - 1) / 2 : ℕ) : ZMod 2) * vBit (slotToRat p a : Padic (p i)) *
          vBit (slotToRat p b : Padic (p i)) =
        unit p i a * val i b + (unit p i b + sign (p i) * val i b) * val i a := by
      rw [hua, hva, hub, hvb, heps]; ring
    simp only [Hilbert, hilbAtSlot, hilbPadic]
    rw [ite_congr (propext hiso) (fun _ => rfl) (fun _ => rfl), hformula]
    generalize unit p i a * val i b + (unit p i b + sign (p i) * val i b) * val i a = z
    have hz : z = 0 ∨ z = 1 := by fin_cases z <;> first | left; rfl | right; rfl
    rcases hz with rfl | rfl <;> simp

/-- **Bridge 4b**: Global product formula for the actual `ℝ`/`ℚ_[2]`/`ℚ_[p]` conic-isotropy
Hilbert symbols on `Symbols.Slot ι`. -/
theorem conic_isotropy_product_formula {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (a b : Slot ι) :
    ∑ v : Slot ι, hilbAtSlot p hp v a b = 0 := by
  have heq : (fun v => hilbAtSlot p hp v a b) = (fun v => Hilbert p v a b) := by
    ext v; exact (symbols_hilbert_eq_conic_isotropy p hp ho hi v a b).symm
  rw [heq]
  exact Symbols.product_formula p hp ho hi a b

/-! ### Bridge 4c: Schaefer `x - T` Descent & Real Complementary Lagrangians -/

/-- **Bridge 4c**: Real-place complementary Lagrangians `L_+` and `L_-` of dimension `g`
inside the `2g`-dimensional Weil space `(V, B)` from Schaefer `x - T` descent. -/
theorem schaefer_real_complementary_lagrangians (g : ℕ) (hg : 1 ≤ g)
    (e : Fin (2 * g + 1) → ℝ) (he : StrictMono e) (D : ℝ) (hD : D ≠ 0) :
    letI := Classical.propDecidable
    let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
      Finset.univ.sum (fun i => u i * v i)
    let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
    let sgnBit : ℝ → ZMod 2 := fun r => if r < 0 then 1 else 0
    let Img : Set (Fin (2 * g + 1) → ZMod 2) :=
      {u | ∃ x : ℝ, 0 < D * Finset.univ.prod (fun i => x - e i) ∧
          u = fun i => sgnBit (D * (x - e i))} ∪
      {u | ∃ j : Fin (2 * g + 1),
          u = fun i => sgnBit (if i = j
            then (Finset.univ.erase j).prod (fun k => e j - e k)
            else D * (e j - e i))}
    let Lpos : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | ∃ j : Fin g,
        u = fun i : Fin (2 * g + 1) =>
          if i.val = 2 * j.val + 1 ∨ i.val = 2 * j.val + 2 then 1 else 0}
    let Lneg : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | ∃ j : Fin g,
        u = fun i : Fin (2 * g + 1) =>
          if i.val = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0}
    Submodule.span (ZMod 2) Img = (if 0 < D then Lpos else Lneg) ∧
    Lpos ≤ V ∧ Lneg ≤ V ∧
    Module.finrank (ZMod 2) Lpos = g ∧ Module.finrank (ZMod 2) Lneg = g ∧
    (∀ u ∈ V, (∀ x ∈ Lpos, B x u = 0) ↔ u ∈ Lpos) ∧
    (∀ u ∈ V, (∀ x ∈ Lneg, B x u = 0) ↔ u ∈ Lneg) ∧
    Lpos ⊓ Lneg = ⊥ ∧ Lpos ⊔ Lneg = V :=
  (Conjectures.Erdos.Ms24AllgenusSchaeferDescentAndRealLagrangianImages).2.2 g hg e he D hD

/-! ### Bridge 4e: Star-Inertia Commutant Rigidity, `1 + 4 M_d(ℤ_[2])`, and `g = 2` Polarization -/

/-- **Bridge 4e-i**: Star-inertia commutant rigidity over `PadicInt 2` (§7.1). -/
theorem star_inertia_commutant_scalar (g : ℕ) (hg : 1 ≤ g)
    (ω : (Fin (2 * g) → PadicInt 2) →ₗ[PadicInt 2]
         (Fin (2 * g) → PadicInt 2) →ₗ[PadicInt 2] PadicInt 2)
    (halt : ∀ x, ω x x = 0)
    (hred : ∀ u v, PadicInt.toZMod (ω u v) =
      (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (u i) * PadicInt.toZMod (v i))) +
      (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (u i))) *
      (Finset.univ.sum (fun i : Fin (2 * g) => PadicInt.toZMod (v i))))
    (v : Fin (2 * g) → (Fin (2 * g) → PadicInt 2)) (c : Fin (2 * g) → PadicInt 2)
    (hv : ∀ i j : Fin (2 * g), PadicInt.toZMod (v i j) = if j = i then (1 : ZMod 2) else 0)
    (hc : ∀ i : Fin (2 * g), c i ≠ 0)
    (T : Module.End (PadicInt 2) (Fin (2 * g) → PadicInt 2))
    (hcomm : ∀ i : Fin (2 * g), ∃ n : ℕ, 1 ≤ n ∧
      T.comp (((1 : Module.End (PadicInt 2) (Fin (2 * g) → PadicInt 2)) +
        c i • (ω (v i)).smulRight (v i)) ^ n) =
      (((1 : Module.End (PadicInt 2) (Fin (2 * g) → PadicInt 2)) +
        c i • (ω (v i)).smulRight (v i)) ^ n).comp T) :
    ∃ r : PadicInt 2, T = r • (1 : Module.End (PadicInt 2) (Fin (2 * g) → PadicInt 2)) :=
  (Conjectures.Erdos.Ms24AllgenusStarInertiaSimplicityAndG2Polarization).1
    g hg ω halt hred v c (fun i j => by convert hv i j) hc T hcomm

/-- **Bridge 4e-ii**: Torsion-freeness of `1 + 4 M_d(PadicInt 2)` (App. B.5). -/
theorem congruence_subgroup_mod_four_torsion_free (d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) (PadicInt 2)) (n : ℕ) (hn : 1 ≤ n)
    (h : (1 + (4 : PadicInt 2) • A) ^ n = 1) : A = 0 :=
  (Conjectures.Erdos.Ms24AllgenusStarInertiaSimplicityAndG2Polarization).2.1 d hd A n hn
    (by convert h)

/-- **Bridge 4e-iii**: Genus-2 principal polarization splitting (`x*z - 2*y^2 = 1`, App. B.6). -/
theorem genus2_principal_polarization_splitting (x y z : ℤ)
    (hx : 0 < x) (hz : 0 < z) (hdet : x * z - 2 * y ^ 2 = 1) :
    (∃ u v : ℤ, x * u ^ 2 + 4 * y * u * v + 2 * z * v ^ 2 = 1) ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℤ,
      (Matrix.det P = 1 ∨ Matrix.det P = -1) ∧
      Matrix.transpose P * Matrix.of ![![x, 2 * y], ![2 * y, 2 * z]] * P =
        Matrix.of ![![1, 0], ![0, 2]]) := by
  convert (Conjectures.Erdos.Ms24AllgenusStarInertiaSimplicityAndG2Polarization).2.2 x y z hx hz hdet

end AllGenusPrimeTwist.Community
end
