import Mathlib
import EffectivePCFAndArborealGalois.LayerGrowth
import EffectivePCFAndArborealGalois.OddPrimitive
import EffectivePCFAndArborealGalois.CriticalDenominators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.IndexCertificate

export EffectivePCFAndArborealGalois.PreimageAction (quad Γ Ω label action child child_transport changeSign)
export EffectivePCFAndArborealGalois.LayerGrowth (Switches last leaf_value tail_index)
export EffectivePCFAndArborealGalois.BinaryPortraits (Leaf move move_one move_mul)
export EffectivePCFAndArborealGalois.OddPrimitive (term criticalInt Primitive earlier Pullback fresh_branch)
export EffectivePCFAndArborealGalois.CriticalDenominators (PCF critical)
export EffectivePCFAndArborealGalois.ArborealInterfaces (EffectiveABC)

theorem inverse_move {n : ℕ} (m k a : ℚ) (σ : Γ) (v : Leaf n) :
    move n (action m k a n σ) (move n (action m k a n σ.symm) v) = v := by
  rw [← move_mul, ← map_mul, show σ * σ.symm = 1 from mul_inv_cancel σ, map_one, move_one]

theorem conjugate {m k a : ℚ} {n : ℕ} {u : Leaf n} {τ : Γ}
    (h : Switches m k a n {u} τ) (σ : Γ) :
    Switches m k a n {move n (action m k a n σ) u} (σ * τ * σ.symm) := by
  classical
  intro v i
  let w := move n (action m k a n σ.symm) v
  let j := changeSign k σ.symm (label m k n a v) * i
  have e : σ.symm (last m k a n v i) = last m k a n w j := by
    rw [last, child_transport, leaf_value]
    rfl
  have iff : w = u ↔ v = move n (action m k a n σ) u := by
    constructor
    · intro hw
      rw [← hw, inverse_move]
    · intro hv
      unfold w
      rw [hv]
      exact inverse_move m k a σ.symm u
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, h]
  have ea : σ (last m k a n w j) = last m k a n v i := by rw [← e, AlgEquiv.apply_symm_apply]
  have opp (x : Leaf n) (s : ℤˣ) :
      last m k a n x (-s) = 2*(m:Ω) - last m k a n x s := by
    simp [last, child, PreimageAction.scalar]
    ring
  by_cases hu : w = u
  · simp only [Finset.mem_singleton, hu, iff.mp hu, ↓reduceIte]
    rw [hu] at ea
    rw [opp, map_sub, map_mul, map_ofNat, map_ratCast, ea, opp, iff.mp hu]
  · simp only [Finset.mem_singleton, hu, mt iff.mpr hu, ↓reduceIte, ea]

theorem no_return {c : ℤ} (h : ¬PCF 2 c) {n : ℕ} (hn : 0 < n) :
    critical 2 c n ≠ 0 := by
  intro e
  have he : Function.IsPeriodicPt (fun x : ℚ => x^2+c) n 0 := e
  apply h
  apply ((Finset.range n).finite_toSet.image (critical 2 c)).subset
  rintro _ ⟨j,rfl⟩
  exact ⟨j%n, Finset.mem_range.mpr (Nat.mod_lt _ hn), he.iterate_mod_apply j⟩

theorem integral_cast (c : ℤ) (n : ℕ) : (criticalInt c n : ℚ) = critical 2 c n := by
  induction n with
  | zero => simp [criticalInt, critical]
  | succ n ih =>
    unfold criticalInt at *
    rw [Function.iterate_succ_apply', Int.cast_add, Int.cast_pow, ih, CriticalDenominators.step]

theorem term_nonzero {c : ℤ} (h : ¬PCF 2 c) {n : ℕ} (hn : 0 < n) : term c n ≠ 0 := by
  intro he
  apply no_return h hn
  rw [← integral_cast]
  exact_mod_cast (Int.natAbs_eq_zero.mp he)

theorem tree_regular {c : ℤ} (h : ¬PCF 2 c) (j : ℕ) :
    (quad ((0:ℚ):Ω) ((c:ℚ):Ω))^[j] ((c:ℚ):Ω) ≠ ((0:ℚ):Ω) := by
  have e (n : ℕ) : (critical 2 c (n+1) : Ω) = (quad ((0:ℚ):Ω) ((c:ℚ):Ω))^[n] ((c:ℚ):Ω) := by
    induction n with
    | zero => simp [critical]
    | succ n ih =>
      rw [CriticalDenominators.step, Rat.cast_add, Rat.cast_pow, ih, Function.iterate_succ_apply']
      simp [quad]
  rw [← e]
  exact (Rat.cast_injective.ne (no_return h (Nat.succ_pos j)))

/-- One factor at level n+1, with the estimates for its threefold pullback. -/
structure Branch (c : ℤ) (n : ℕ) where
  value : ℕ
  other : ℕ
  factor : term c (n+1) = value * other
  overlap : ∀ p, Nat.Prime p → p ∣ value → p ∣ other → p ∣ earlier c (n+1)
  scale : ℝ
  degree : ℝ
  cost : ℝ
  epsilon : ℝ
  nonneg : 0 ≤ cost
  large : 4 * cost < scale
  positive : 0 < epsilon
  small : epsilon * degree ≤ 1/2
  pull : Pullback value (earlier c (n+1)) scale degree cost epsilon

/-- Orbit partition, transitivity inside a part and the local inertia input.
The index and layer sizes are not fields of this record. -/
structure Layer (c : ℤ) (n : ℕ) where
  part : Leaf n → Bool
  data : ∀ i, (∃ v, part v = i) → Branch c n
  transitive : ∀ v w, part v = part w → ∃ σ : Γ, move n (action 0 c 0 n σ) v = w
  inertia : ∀ i hi p, p ∣ (data i hi).value → Primitive c (n+1) p →
    ∃ v : Leaf n, part v = i ∧ ∃ τ, Switches 0 c 0 n {v} τ

theorem branch_prime (abc : EffectiveABC) {c : ℤ} (h : ¬PCF 2 c) {n : ℕ} (B : Branch c n) :
    ∃ p, p ∣ B.value ∧ Primitive c (n+1) p := by
  have nz := term_nonzero h (Nat.succ_pos n)
  rw [B.factor] at nz
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp nz
  have he : earlier c (n+1) ≠ 0 := mul_ne_zero (by decide)
    (Finset.prod_ne_zero_iff.mpr (fun _ hj => term_nonzero h (Finset.mem_Icc.mp hj).1))
  exact fresh_branch abc B.factor hl hr B.overlap he B.nonneg B.large B.positive B.small B.pull

theorem effective_index (abc : EffectiveABC) {c : ℤ} (h : ¬PCF 2 c) {N : ℕ}
    (layers : ∀ n ≥ N, Layer c n) (l : ℕ) (hl : N ≤ l) :
    (action 0 c 0 l).range.index ≤ 2^(2^N-1) := by
  apply tail_index (tree_regular h) _ l hl
  intro n hn w
  let L := layers n hn
  have hi : ∃ v, L.part v = L.part w := ⟨w,rfl⟩
  obtain ⟨p,hp,ht⟩ := branch_prime abc h (L.data _ hi)
  obtain ⟨v,hv,τ,he⟩ := L.inertia _ hi p hp ht
  obtain ⟨σ,hσ⟩ := L.transitive _ _ hv
  exact ⟨_, hσ ▸ conjugate he σ⟩

end EffectivePCFAndArborealGalois.IndexCertificate

#print axioms EffectivePCFAndArborealGalois.IndexCertificate.inverse_move
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.conjugate
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.no_return
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.integral_cast
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.term_nonzero
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.tree_regular
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.branch_prime
#print axioms EffectivePCFAndArborealGalois.IndexCertificate.effective_index
