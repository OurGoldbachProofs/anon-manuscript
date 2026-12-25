import TwistCompatibility.Genus2.Family.RootSymbols

noncomputable section
namespace TwistCompatibility.Genus2.Curves.SquareClass

open CurveH

local notation "𝔹" => ZMod 2

def marker (p : ℕ) := if p = 2 then 4 else 2

/-- Unit residue, using the Jacobi character at odd primes. -/
def unit (p : ℕ) (u : ℤ) : ℕ :=
  if p = 2 then (u % 8).toNat / 2 else (symbol p u).val

theorem unit_bound (p : ℕ) (u : ℤ) : unit p u < marker p := by
  unfold unit marker
  split <;> omega

theorem euler {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ p ∣ u.natAbs) :
    unitCode p u = unit p u := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with h|h
  · subst p; rfl
  have hn : p ≠ 2 := by omega
  have nz : (u : ZMod p) ≠ 0 := by
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  have hv : (↑(u % (p : ℤ)).toNat : ZMod p) = (u : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)),
      ZMod.intCast_mod]
  have he : (u % (p : ℤ)).toNat ^ ((p-1)/2) % p = 1 ↔ jacobiSym u p = 1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p nz, ZMod.euler_criterion p nz]
    have hs := ZMod.natCast_eq_natCast_iff ((u % (p : ℤ)).toNat ^ ((p-1)/2)) 1 p
    rw [Nat.cast_pow, hv, Nat.cast_one,show (p-1)/2 = p/2 by omega] at hs
    rw [hs, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, show (p-1)/2 = p/2 by omega]
  unfold unitCode unit
  rw [ite_eq_right (by simpa using hn), ite_eq_right hn]
  unfold symbol
  by_cases h1 : jacobiSym u p = 1 <;> simp [he,h1]

theorem toggle (p k u : ℕ) (hu : u < marker p) :
    marker p ^^^ (marker p * (k%2) + u) = marker p * ((k+1)%2) + u := by
  have he : (k+1)%2 = (k%2+1)%2 := by omega
  rw [he]
  have h2 : ∀ a : Fin 2, ∀ b : Fin 4, 4 ^^^ (4 * a.val + b.val) =
      4 * ((a.val+1)%2) + b.val := by decide
  have h1 : ∀ a b : Fin 2, 2 ^^^ (2 * a.val + b.val) =
      2 * ((a.val+1)%2) + b.val := by decide
  unfold marker at hu ⊢
  split at hu
  · rename_i h
    rw [ite_eq_left h]
    exact h2 ⟨k%2,by omega⟩ ⟨u,hu⟩
  · rename_i h
    rw [ite_eq_right h]
    exact h1 ⟨k%2,by omega⟩ ⟨u,hu⟩

def FiniteCode (p : ℕ) (a : ℤ) (z : ℕ) : Prop :=
  ∃ (k : ℕ) (u : ℤ), a = (p:ℤ)^k * u ∧ ¬ p ∣ u.natAbs ∧
    z = marker p * (k%2) + unit p u

/-- Bounds on the scalar exclude exhaustion of the division budget. -/
theorem finite_aux {p : ℕ} (hp : p.Prime) (n : ℕ) (a : ℤ)
    (h : scalarAux p n a < 8) : FiniteCode p a (scalarAux p n a) := by
  induction n generalizing a with
  | zero => simp [scalarAux] at h
  | succ n ih =>
    rw [scalarAux] at h ⊢
    split at h
    · rename_i hd
      rw [ite_eq_left hd]
      have hm : marker p < 2^3 := by unfold marker; split <;> decide
      have he : marker p = (if p == 2 then 4 else 2) := by simp [marker]
      rw [←he] at h ⊢
      have hl := Nat.xor_lt_two_pow hm h
      rw [Nat.xor_xor_cancel_left] at hl
      obtain ⟨k,u,ha,hu,hz⟩ := ih _ hl
      refine ⟨k+1,u,?_,hu,?_⟩
      · rw [pow_succ',mul_assoc,←ha]
        exact (Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr (beq_iff_eq.mp hd))).symm
      · rw [hz,toggle _ _ _ (unit_bound _ _)]
    · rename_i hd
      rw [ite_eq_right hd]
      have ha : ¬ p ∣ a.natAbs := by
        rwa [←Int.natCast_dvd,Int.dvd_iff_emod_eq_zero,←beq_iff_eq]
      exact ⟨0,a,by simp,ha,by simp [euler hp ha]⟩

theorem value {p : ℕ} (hp : p.Prime) {a : ℤ} {z : ℕ} (h : FiniteCode p a z) :
    ∃ u : ℤ, a = (p:ℤ)^(a.natAbs.factorization p) * u ∧ ¬ p ∣ u.natAbs ∧
      z = marker p * (a.natAbs.factorization p % 2) + unit p u := by
  obtain ⟨k,u,he,hu,hz⟩ := h
  have hn : u.natAbs ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  have hv : a.natAbs.factorization p = k := by
    rw [he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn, Nat.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hu,hp.factorization_self]
  rw [hv]
  exact ⟨u,he,hu,hz⟩

def Code (p : ℕ) (a : ℤ) (z : ℕ) : Prop :=
  if p = 0 then z = (if a < 0 then 1 else 0) else FiniteCode p a z

theorem scalar_code {p : ℕ} (hp : p = 0 ∨ p.Prime) (a : ℤ) (h : scalar p a < 8) :
    Code p a (scalar p a) := by
  rcases hp with rfl | hp
  · simp [scalar,Code]
  · simp only [scalar,Code,beq_iff_eq,hp.ne_zero,↓reduceIte] at h ⊢
    exact finite_aux hp 20 a h

end TwistCompatibility.Genus2.Curves.SquareClass
