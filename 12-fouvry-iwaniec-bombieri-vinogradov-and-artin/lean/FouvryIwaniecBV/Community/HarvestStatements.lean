import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Exact harvested statement definitions for both standalone pure-Mathlib
community-proved tasks integrated into Manuscript 12 (`FouvryIwaniecBV`).

Each `Prop` definition matches the corresponding verbatim harvested theorem in
`lean/Harvested/Conjectures/Goldbach/Ms12*.lean` (`import Mathlib` only, zero `open`).
-/

namespace FouvryIwaniecBV.Community

noncomputable section

/-- Task 01 (`L-goldbach-ms12-type1-short-arc-root-spacing-and-d3-pell-obstruction`, §§3.3 & 5.2): Gaussian-integer primitive generator bijection, Type I short-arc root spacing, general-D slicing separation, and infinite D = 3 Pell obstruction family. -/
def CommunityMs12Type1ShortArcRootSpacingAndD3PellObstructionStmt : Prop :=
  (letI := Classical.propDecidable;
  ((∀ (d ν : ℕ), 3 ≤ d → ν < d → d ∣ ν ^ 2 + 1 →
      ∃! ab : ℤ × ℕ,
        2 ≤ ab.2 ∧
        ab.1.natAbs < ab.2 ∧
        Nat.Coprime ab.1.natAbs ab.2 ∧
        ab.1 ^ 2 + (ab.2 : ℤ) ^ 2 = (d : ℤ) ∧
        (d : ℤ) ∣ (ab.2 : ℤ) * (ν : ℤ) + ab.1) ∧
    (∀ (d ν : ℕ) (a : ℤ) (b : ℕ),
      3 ≤ d → ν < d → d ∣ ν ^ 2 + 1 →
      2 ≤ b → a.natAbs < b → Nat.Coprime a.natAbs b →
      a ^ 2 + (b : ℤ) ^ 2 = (d : ℤ) →
      (d : ℤ) ∣ (b : ℤ) * (ν : ℤ) + a →
      let k : ℤ := ((b : ℤ) * (ν : ℤ) + a) / (d : ℤ)
      b ^ 2 < d ∧
      1 ≤ k ∧ k < (b : ℤ) ∧
      (b : ℤ) ∣ k * a - 1 ∧
      ((ν : ℚ) / (d : ℚ) = (k : ℚ) / (b : ℚ) - (a : ℚ) / ((b : ℚ) * (d : ℚ)))) ∧
    (∀ (a : ℤ) (b : ℕ),
      2 ≤ b → a.natAbs < b → Nat.Coprime a.natAbs b →
      let d : ℕ := a.natAbs ^ 2 + b ^ 2
      ∃! ν : ℕ, ν < d ∧ d ∣ ν ^ 2 + 1 ∧ (d : ℤ) ∣ (b : ℤ) * (ν : ℤ) + a) ∧
    (∀ (X : ℕ), 1 ≤ X →
      (Finset.Icc 1 X).sum (fun d =>
        ((Finset.range d).filter (fun ν => d ∣ ν ^ 2 + 1)).card) ≤ X)) ∧
  ((∀ (q T : ℕ) (x0 : ℝ),
      1 ≤ q → 1 ≤ T →
      ((((Finset.Ico T (2 * T)).filter (fun d => Nat.Coprime d q)).sum (fun d =>
        ((Finset.range d).filter (fun ν =>
          d ∣ ν ^ 2 + 1 ∧
          ∃ k : ℤ,
            x0 ≤ ((((ν : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) ∧
            ((((ν : ZMod d) * (q : ZMod d)⁻¹).val : ℕ) : ℝ) / (d : ℝ) + (k : ℝ) ≤
              x0 + 1 / ((q : ℝ) * Real.sqrt (T : ℝ)))).card) : ℕ) : ℝ) ≤
        (9 / 4 : ℝ) * Real.sqrt (T : ℝ) + 4) ∧
    (∀ (D q T d1 d2 ν1 ν2 : ℕ),
      1 ≤ D → 1 ≤ q → 1 ≤ T →
      T ≤ d1 → d1 < 2 * T → T ≤ d2 → d2 < 2 * T →
      Nat.Coprime d1 q → Nat.Coprime d2 q →
      ν1 < d1 → ν2 < d2 →
      d1 ∣ ν1 ^ 2 + D → d2 ∣ ν2 ^ 2 + D →
      (d1 ≠ d2 ∨ ν1 ≠ ν2) →
      (Nat.sqrt (2 * D) + 1) * (d1 - T) / T = (Nat.sqrt (2 * D) + 1) * (d2 - T) / T →
      ∀ k : ℤ,
        1 / (2 * Real.sqrt 2 * (q : ℝ) * (T : ℝ)) <
          |((((ν1 : ZMod d1) * (q : ZMod d1)⁻¹).val : ℕ) : ℝ) / (d1 : ℝ) -
            ((((ν2 : ZMod d2) * (q : ZMod d2)⁻¹).val : ℕ) : ℝ) / (d2 : ℝ) - (k : ℝ)|)) ∧
  (let pell : ℕ → ℕ × ℕ := fun j =>
     Nat.rec (1, 0) (fun _ p => (469 * p.1 + 1080 * p.2, 360 * p.1 + 829 * p.2)) j
   ∀ j : ℕ, 1 ≤ j →
     let d : ℕ := (pell j).1
     let c : ℕ := (pell j).2
     let D0 : ℕ := d ^ 2 + 3 * c ^ 2
     let D1 : ℕ := (c + d) ^ 2 + 3 * c ^ 2
     ((d : ℤ) ^ 2 + (c : ℤ) * (d : ℤ) - 3 * (c : ℤ) ^ 2 = 1) ∧
     (D0 < D1 ∧ D1 < 2 * D0) ∧
     Nat.Coprime (D0 * D1) 6 ∧
     (D0 < (pell (j + 1)).1 ^ 2 + 3 * (pell (j + 1)).2 ^ 2) ∧
     (∃ N0 N1 : ℤ,
       (D0 : ℤ) ∣ N0 ^ 2 + 3 ∧
       (D1 : ℤ) ∣ N1 ^ 2 + 3 ∧
       N1 * (D0 : ℤ) - N0 * (D1 : ℤ) = 1)))

/-- Task 02 (`L-goldbach-ms12-primitive-conic-lifts-and-projection-second-moment`, §§2.1–2.2): Primitive binary quadratic conic congruence lift bounds, projection second-moment upper bound, and diagonal prime-power bound. -/
def CommunityMs12PrimitiveConicLiftsAndProjectionSecondMomentStmt : Prop :=
  (letI := Classical.propDecidable;
  (∀ (a0 c d : ℤ),
    0 < a0 →
    0 < a0 * d - c ^ 2 →
    Nat.gcd a0.natAbs (Nat.gcd (2 * c).natAbs d.natAbs) = 1 →
    let D : ℕ := (a0 * d - c ^ 2).toNat
    (∀ (q h : ℕ) [NeZero q] [NeZero h] (hh : h ∣ q) (s : ZMod q) (δ1 δ2 : ZMod h),
      Nat.Coprime s.val q →
      ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun x =>
        ((a0 : ZMod q) * x.1 ^ 2 + 2 * (c : ZMod q) * x.1 * x.2 + (d : ZMod q) * x.2 ^ 2 = s) ∧
        ZMod.castHom hh (ZMod h) x.1 = δ1 ∧
        ZMod.castHom hh (ZMod h) x.2 = δ2)).card : ℚ) ≤
        (8 : ℚ) * ((2 : ℚ) ^ (Nat.gcd D q).primeFactors.card) *
          ((q : ℚ) / (h : ℚ)) *
          (q.primeFactors.prod (fun p => (1 : ℚ) + 1 / (p : ℚ))))) ∧
    (∀ (h : ℕ) [NeZero h] (ξ1 ξ2 : ℤ) (s : ZMod h),
      Nat.gcd (Nat.gcd ξ1.natAbs ξ2.natAbs) h = 1 →
      Nat.gcd s.val h ∣ D →
      let n_h : ZMod h → ℕ := fun b =>
        ((Finset.univ : Finset (ZMod h × ZMod h)).filter (fun x =>
          ((a0 : ZMod h) * x.1 ^ 2 + 2 * (c : ZMod h) * x.1 * x.2 + (d : ZMod h) * x.2 ^ 2 = s) ∧
          (ξ1 : ZMod h) * x.1 + (ξ2 : ZMod h) * x.2 = b)).card
      ((Finset.univ : Finset (ZMod h)).sum (fun b => (n_h b) ^ 2)) ≤
        h * (Nat.gcd D h) ^ 6 *
          (h.primeFactors.prod (fun p => 64 * (h.factorization p + 1))))) ∧
  (∀ (D p e : ℕ) [NeZero (p ^ e)] (a : ZMod (p ^ e)),
    1 ≤ D → p.Prime →
    Nat.Coprime a.val (p ^ e) →
    let rho : ZMod (p ^ e) → ℕ := fun b =>
      ((Finset.univ : Finset (ZMod (p ^ e))).filter (fun v =>
        b ^ 2 + (D : ZMod (p ^ e)) * v ^ 2 = a)).card
    ((Finset.univ : Finset (ZMod (p ^ e))).sum (fun b => (rho b) ^ 2)) ≤
      64 * (e + 1) * Nat.gcd D (p ^ e) * (p ^ e)))

abbrev Task01Stmt : Prop := CommunityMs12Type1ShortArcRootSpacingAndD3PellObstructionStmt
abbrev Task02Stmt : Prop := CommunityMs12PrimitiveConicLiftsAndProjectionSecondMomentStmt

end
end FouvryIwaniecBV.Community
