import GaloisEmbeddingAndMassey.WangReciprocity
import GaloisEmbeddingAndMassey.ShortWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

variable {m d k : ℕ}

/-- A new odd prime with full inertia and the requested values on old primes. -/
def Auxiliary (p : Fin k → ℕ) (q : ℕ) (row : Option (Fin k) → ZMod m) : Prop :=
  ∃ (_ : Fact q.Prime), q ≠ 2 ∧ (∀ i, q ≠ p i) ∧
    ∃ χ : LocalChar ℚ_[q] m, χ.value (q : ℚ_[q]) = 0 ∧
      (∃ z : ℚ_[q], ‖z‖ = 1 ∧ χ.value z = 1) ∧ χ.value 2 = row none ∧
      ∀ i, χ.value (p i) = row (some i)

/-- The Kummer and prime-counting input supplies only the even rows. -/
def Supply (p : Fin k → ℕ) (W : Finset ℕ) (M d : ℕ) : Prop :=
  ∀ row : Option (Fin k) → ZMod (8 * d), Even (row none).val →
    ∃ A : Finset ℕ, A ⊆ W ∧ M ≤ A.card ∧ ∀ q ∈ A, Auxiliary p q row

/-- Assemble the supply from a single conjugacy condition per row. -/
theorem supply_of_endpoints {N D X H M : ℕ} {p : Fin k → ℕ} (hx : 2 ≤ X)
    (hh : H ≤ X) (hD : 0 < D)
    (large : 400 * D * Real.sqrt X * Window.height N X ^ 2 ≤ (H : ℝ))
    (cap : (M : ℝ) ≤ H / (2 * D * Real.log (2 * (X : ℝ))))
    (frob : ∀ row : Option (Fin k) → ZMod (8 * d), Even (row none).val →
      ∃ (δ : ℝ) (C : ℕ → Prop), 1 ≤ D * δ ∧ Window.Endpoints N D X H δ C ∧
        ∀ q, q.Prime → ¬q ∣ N → C q → Auxiliary p q row) :
    Supply p (Window.interval N (fun _ => True) X H) M d := by
  intro row hr
  obtain ⟨δ, C, hδ, he, hC⟩ := frob row hr
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hd' : 0 < δ := pos_of_mul_pos_right (by linarith : 0 < D * δ) hd.le
  refine ⟨Window.interval N C X H, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨a, b, c, e, _⟩ := (Window.member _ _ _ _ _).mp hq
    exact (Window.member _ _ _ _ _).mpr ⟨a, b, c, e, trivial⟩
  · have hX : (2 : ℝ) ≤ X := by exact_mod_cast hx
    have hH : (H : ℝ) ≤ X := by exact_mod_cast hh
    have hL : 0 < Real.log (X + (H : ℝ)) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) H])
    have hU : 0 < Real.log (2 * (X : ℝ)) := Real.log_pos (by linarith)
    have hlog : Real.log (X + (H : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hb : (M : ℝ) ≤ δ * H / (2 * Real.log (X + (H : ℝ))) := by
      refine cap.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
      have hstep := mul_le_mul_of_nonneg_right hδ hU.le
      have hlower := mul_le_mul_of_nonneg_left (hlog.trans (by simpa using hstep))
        (Nat.cast_nonneg (α := ℝ) H)
      linarith only [hlower]
    exact_mod_cast hb.trans (Window.lower N D X H δ C hx hd' large he)
  · intro q hq
    obtain ⟨_, _, a, b, c⟩ := (Window.member _ _ _ _ _).mp hq
    exact hC q a b c

theorem initial_parity (hd : 0 < d) (p : Fin k → ℕ) [hp : ∀ i, Fact (p i).Prime]
    (ho : ∀ i, p i ≠ 2) (ψ : ∀ i, LocalChar ℚ_[p i] (8 * d)) :
    Even (∑ i, (ψ i).value 2).val := by
  rw [← half_turn hd, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ =>
    (half_turn hd _).mpr (odd_unit_parity hd (p i) (ho i) (ψ i))

theorem auxiliary_iff (hd : 0 < d) {p : Fin k → ℕ} [hp : ∀ i, Fact (p i).Prime]
    (ho : ∀ i, p i ≠ 2) (ψ : ∀ i, LocalChar ℚ_[p i] (8 * d))
    (old target : Option (Fin k) → ZMod (8 * d))
    (he : old none = ∑ i, (ψ i).value 2)
    {W : Finset ℕ} {M : ℕ} (hM : 0 < M) (h : Supply p W M d) :
    (∃ A : Finset ℕ, A ⊆ W ∧ M ≤ A.card ∧
      ∀ q ∈ A, ∃ row, Rows old target row ∧ Auxiliary p q row) ↔
      Even (target none).val := by
  have hpar : Even (old none).val := by rw [he]; exact initial_parity hd p ho ψ
  rw [← correction_iff hd old target hpar]
  constructor
  · rintro ⟨A, _, hs, hrow⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (hM.trans_le hs)
    obtain ⟨row, hr, hq', hn, _, χ, _, _, heq, _⟩ := hrow q hq
    exact ⟨row, hr, heq ▸ odd_unit_parity hd q hn χ⟩
  · rintro ⟨row, hr, heven⟩
    obtain ⟨A, hA, hsize, hall⟩ := h row heven
    exact ⟨A, hA, hsize, fun q hq => ⟨row, hr, hall q hq⟩⟩

/-- A power-residue row in additive coordinates. The second test makes the
base a nonsquare for a prime modulus. -/
def residueRow (q g u m : ℕ) (values : List (ℕ × ℕ)) : Bool :=
  let e := (q - 1) / m
  ((q - 1) % m == 0) && (g ^ ((q - 1) / 2) % q == q - 1) &&
    values.all (fun v => (v.1 ^ (e * u) % q == g ^ (e * v.2) % q))

theorem row_primes :
    Nat.Prime 193 ∧ Nat.Prime 241 ∧ Nat.Prime 257 ∧ Nat.Prime 337 := by norm_num

theorem sixteen_table :
    residueRow 193 5 1 16 [(2,2),(241,12),(257,12),(337,0)] = true ∧
    residueRow 241 7 3 16 [(2,10),(193,2),(257,8),(337,4)] = true ∧
    residueRow 257 3 5 16 [(2,0),(193,0),(241,0),(337,3)] = true ∧
    residueRow 337 5 1 16 [(2,0),(193,12),(241,2),(257,9)] = true ∧
    (193 % 64 = 1 ∧ 241 % 64 = 5 ^ 4 % 64 ∧ 257 % 64 = 1 ∧ 337 % 64 = 5 ^ 12 % 64) := by
  decide +kernel

theorem sixteen_balance :
    (4 + 2 + 10 + 0 + 0 : ZMod 16) = 0 ∧
    (2 + 0 + 2 + 0 + 12 : ZMod 16) = 0 ∧
    (14 + 4 + 12 + 0 + 2 : ZMod 16) = 0 ∧
    (3 + 0 + 12 + 8 + 9 : ZMod 16) = 0 ∧
    (13 + 12 + 0 + 4 + 3 : ZMod 16) = 0 := by decide +kernel

theorem eight_table :
    residueRow 193 5 1 8 [(2,2),(241,4),(257,4),(337,0)] = true ∧
    residueRow 241 7 3 8 [(2,2),(193,2),(257,0),(337,4)] = true ∧
    residueRow 257 3 5 8 [(2,0),(193,0),(241,0),(337,3)] = true ∧
    residueRow 337 5 1 8 [(2,0),(193,4),(241,2),(257,1)] = true ∧
    (193 % 32 = 1 ∧ 241 % 32 = 5 ^ 4 % 32 ∧ 257 % 32 = 1 ∧ 337 % 32 = 5 ^ 4 % 32) := by
  decide +kernel

theorem eight_balance :
    (4 + 2 + 2 + 0 + 0 : ZMod 8) = 0 ∧
    (2 + 0 + 2 + 0 + 4 : ZMod 8) = 0 ∧
    (6 + 4 + 4 + 0 + 2 : ZMod 8) = 0 ∧
    (3 + 0 + 4 + 0 + 1 : ZMod 8) = 0 ∧
    (5 + 4 + 0 + 4 + 3 : ZMod 8) = 0 := by decide +kernel

end GaloisEmbeddingAndMassey.Wang

