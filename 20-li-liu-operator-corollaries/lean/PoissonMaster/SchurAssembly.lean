import PoissonMaster.SchurSimplex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

abbrev Family := ∀ n, Coord n → Layer

def nextLayer (F : Family) (n : ℕ) (z : Coord n) (x : ℝ) :=
  F (n+1) (insert 0 x z)

structure Symmetric (F : Family) : Prop where
  index : ∀ (n : ℕ) (z : Coord n), (F n z).s = total z
  reorder : ∀ (n : ℕ) (i : Fin (n+1)) (x : ℝ) (z : Coord n),
    F (n+1) (insert i x z) = F (n+1) (insert 0 x z)

abbrev Payoff := Layer → (ℝ → Layer) → ℝ

def level (F : Family) (A : Payoff) (n : ℕ) (z : Coord n) :=
  density z * A (F n z) (nextLayer F n z)

def principal (F : Family) (A : Payoff) (n : ℕ) := ∫ z, level F A n z

def series (F : Family) (A : Payoff) := ∑' n, principal F A n

def volumeMass (p : Layer) (_ : ℝ → Layer) := mass p

def receive (ψ : Layer → ℝ) (p : Layer) (_ : ℝ → Layer) :=
  if p.s = 0 then 0 else ψ p

def debit (ψ : Layer → ℝ) (p : Layer) (f : ℝ → Layer) :=
  ∫ x in 0..p.r, x^2/(p.s+x) * ψ (f x)

structure Converges (F : Family) (A : Payoff) : Prop where
  integrable : ∀ n, Integrable (level F A n)
  summable : Summable (principal F A)

theorem receipt_eq {F : Family} (h : Symmetric F) (ψ : Layer → ℝ)
    (n : ℕ) (z : Coord (n+1)) :
    level F (receive ψ) (n+1) z = density z * ψ (F (n+1) z) := by
  unfold level receive
  by_cases hz : z ∈ simplex (n+1)
  · rw [h.index,ite_eq_right (total_pos hz).ne']
  · rw [density_zero hz,zero_mul,zero_mul]

theorem debit_eq {F : Family} (h : Symmetric F) {ψ : Layer → ℝ}
    (hi : Converges F (receive ψ)) (n : ℕ) :
    Integrable (level F (fun p f => debit ψ p f) n) ∧
    (∫ z, level F (fun p f => debit ψ p f) n z) = principal F (receive ψ) (n+1) := by
  let g := fun z => ψ (F (n+1) z)
  have he : level F (receive ψ) (n+1) = fun z => density z * g z :=
    funext (receipt_eq h ψ n)
  have hs : level F (fun p f => debit ψ p f) n = incoming g := by
    ext z
    dsimp only [level,debit,incoming,Layer.r]
    rw [h.index]
    rfl
  rw [principal,he,hs]
  apply simplex_deletion
  · intro i x z
    unfold g; rw [h.reorder]
  · rw [← he]; exact hi.integrable _

theorem zero_receipt {F : Family} (h : Symmetric F) (ψ : Layer → ℝ) :
    principal F (receive ψ) 0 = 0 := by
  simp [principal, level, receive, h.index, total]

theorem assembly {F : Family} {A : Payoff} {ψ : Layer → ℝ} {M : ℝ}
    (h : Symmetric F) (hg : Converges F volumeMass) (ha : Converges F A)
    (hi : Converges F (receive ψ))
    (hpt : ∀ (n : ℕ) (z : Coord n), z ∈ simplex n →
      let p := F n z
      let f := nextLayer F n z
      A p f + receive ψ p f ≤ M * mass p + debit ψ p f) :
    series F A ≤ M * series F volumeMass := by
  have hstep (n : ℕ) :
      principal F A n + principal F (receive ψ) n ≤
      M*principal F volumeMass n + principal F (receive ψ) (n+1) := by
    obtain ⟨hint,he⟩ := debit_eq h hi n
    rw [← he,principal,principal,principal,← integral_const_mul,
      ← integral_add (ha.integrable _) (hi.integrable _),
      ← integral_add ((hg.integrable _).const_mul M) hint]
    apply integral_mono ((ha.integrable _).add (hi.integrable _))
      (((hg.integrable _).const_mul M).add hint)
    intro z
    simp only [Pi.add_apply,level,volumeMass]
    by_cases hz : z ∈ simplex n
    · linarith only [mul_le_mul_of_nonneg_left (hpt n z hz) (density_pos hz).le]
    · simp [density_zero hz]
  have hshift := (hasSum_nat_add_iff' 1).mpr hi.summable.hasSum
  simp only [Finset.sum_range_one,zero_receipt h,sub_zero] at hshift
  have ht := (ha.summable.add hi.summable).tsum_le_tsum hstep
    ((hg.summable.mul_left M).add hshift.summable)
  rw [ha.summable.tsum_add hi.summable,
    (hg.summable.mul_left M).tsum_add hshift.summable,hshift.tsum_eq,tsum_mul_left] at ht
  exact le_of_add_le_add_right ht

def schurPayoff (a : ℝ → ℝ) (p : Layer) (f : ℝ → Layer) :=
  centreGain a p + (∫ x in 0..p.r, outgoing p f x)

/-- The actual simplex density, with no deletion hypothesis. -/
theorem simplex_budget {F : Family} {a : ℝ → ℝ}
    (h : Symmetric F) (hw : Admissible a)
    (ht : ∀ (n : ℕ) (z : Coord n), z ∈ simplex n → Transition a (F n z) (nextLayer F n z))
    (hg : Converges F volumeMass) (ha : Converges F (schurPayoff a))
    (hi : Converges F (receive (child a))) :
    series F (schurPayoff a) ≤ 879/400 * series F volumeMass := by
  apply assembly h hg ha hi
  intro n z hz
  have hh := ht n z hz
  dsimp only [schurPayoff,receive,debit]
  have he := transition_bound hw hh
  unfold allocation at he
  linarith only [he,layer_budget a hh.regular]

end PoissonMaster.Schur
