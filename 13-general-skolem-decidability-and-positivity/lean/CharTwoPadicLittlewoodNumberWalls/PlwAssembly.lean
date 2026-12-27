module

public import CharTwoPadicLittlewoodNumberWalls.PlwObstructions
public import CharTwoPadicLittlewoodNumberWalls.PlwBinarySharp
public import CharTwoPadicLittlewoodNumberWalls.PlwFrameBinary
public import CharTwoPadicLittlewoodNumberWalls.PlwInfinite
public import CharTwoPadicLittlewoodNumberWalls.PlwDilate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

/-- N counts the interior letters. The two margins have size w-1 each.
The rightmost index read by a square is s+2*d+2*w-2. -/
theorem visible_equivalence (S : ℤ → K) {w : ℕ} (hw : 0 < w) (N : ℕ) :
    (∃ s d : ℕ, w-1 ≤ s ∧ s + 2*d + 2*w-2 < N+2*(w-1) ∧ Square S s d w) ↔
    ∃ t d : ℕ, t+2*d+w ≤ N ∧ Bad (tailAt S ((t+w-1 : ℕ) : ℤ)) d w := by
  constructor
  · rintro ⟨s,d,hl,hr,hs⟩
    obtain ⟨k,hk,hb⟩ := gap_to_bad hw (square_gap hs)
    refine ⟨s-(w-1),k,by omega,?_⟩
    rwa [show s-(w-1)+w-1=s by omega]
  · rintro ⟨t,d,hl,hb⟩
    exact ⟨t+w-1,d,by omega,by omega,bad_square hb⟩

variable {c : ℝ} (P : Polynomial K) (hp : 0 < P.natDegree)

theorem infimum_iff_wall (S : ℤ → K) (hc : 1 < c) :
    0 < littlewoodInfimum c P (digitsAtInfinity P hp (tailAt S 0)).hsum ↔
      ∃ w : ℕ, ∀ s d : ℕ, ¬ Square S s d (w+1) := by
  rw [substituted_positive P hp _ hc]
  constructor
  · rintro ⟨_|w,h⟩
    · exact (no_zero_bound _ h).elim
    exact ⟨w,(bounded_iff_squares (Nat.succ_pos _)).mp h⟩
  · rintro ⟨w,h⟩
    exact ⟨w+1,(bounded_iff_squares (Nat.succ_pos _)).mpr h⟩

theorem sharp_wall_value (S : ℤ → K) (hc : 1 < c) {w s d : ℕ}
    (hw : Square S (s : ℤ) d w) (hn : ∀ x y : ℕ, ¬ Square S x y (w+1)) :
    littlewoodInfimum c P (digitsAtInfinity P hp (tailAt S 0)).hsum =
      (c ^ ((w+1)*P.natDegree))⁻¹ := by
  apply substituted_minimum P hp _ hc ((bounded_iff_squares (Nat.succ_pos _)).mpr hn)
  rintro (_|b) hb
  · exact no_zero_bound _
  intro h
  apply (bounded_iff_squares (Nat.succ_pos _)).mp h s d
  exact fun i j hi hj => hw i j (by omega) (by omega)

theorem all_infinite_fields [Infinite K] (hc : 1 < c) :
    ∃ S : ℕ → K, ∀ Q : Polynomial K, ∀ hq : 0 < Q.natDegree,
      littlewoodInfimum c Q (digitsAtInfinity Q hq S).hsum = (c ^ Q.natDegree)⁻¹ := by
  obtain ⟨S,hS⟩ := infinite_counterexample K
  refine ⟨S, fun Q hq => ?_⟩
  simpa using substituted_minimum Q hq S hc hS (by
    intro b hb
    rw [show b = 0 by omega]
    exact no_zero_bound _)

theorem folding_infimum [CharP K 2] (hc : 1 < c) {U : ℕ → ℕ → K} {a : ℕ → K}
    (h : Folding U a) :
    littlewoodInfimum c P (digitsAtInfinity P hp (U 0)).hsum = 0 := by
  rw [littlewood_zero _ _ hc]
  intro D
  rw [robertson_formal]
  exact folding_littlewood h _

theorem layers_infimum (hc : 1 < c) {U : ℕ → ℕ → K} {period : ℕ}
    (hper : 0 < period) (hu : Layers period U)
    (hs : ∀ n : ℕ, ∃ k ≥ n, HasSeed period (U k)) :
    littlewoodInfimum c P (digitsAtInfinity P hp (U 0)).hsum = 0 := by
  rw [littlewood_zero _ _ hc]
  intro D
  rw [robertson_formal]
  exact layers_littlewood hper hu hs _

end Plw
