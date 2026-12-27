import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.Obstructions

def Fresh {V : Type*} (contact : ℕ → V → Prop) (n : ℕ) (v : V) : Prop :=
  contact n v ∧ ∀ i < n, ¬ contact i v

theorem exactHit {V : Type*} {contact : ℕ → V → Prop} {k n : ℕ}
    (hit : ∀ v, contact k v) (h : k < n) : ¬ ∃ v, Fresh contact n v := by
  rintro ⟨v, _, hx⟩
  exact hx k h (hit v)

theorem powerIterate (a d n : ℕ) : (fun x : ℕ => x ^ d)^[n] a = a ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]

theorem exceptionalPower (a d n p : ℕ) (hp : p.Prime) :
    ¬ Fresh (fun i q => q ∣ (fun x : ℕ => x ^ d)^[i] a) (n+1) p := by
  rintro ⟨h, hn⟩
  rw [powerIterate] at h
  exact hn 0 n.succ_pos (hp.dvd_of_dvd_pow h)

theorem squareFibre (x p : ℕ) (hp : p.Prime) (h : p ∣ (x ^ 2 + 1) - 1) :
    p ^ 2 ∣ (x ^ 2 + 1) - 1 := by
  simp only [Nat.add_sub_cancel] at h ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem extensionKillsSimple {V W : Type*} (below : W → V) (e : W → ℕ)
    (ord : V → ℕ) (ord' : W → ℕ) (law : ∀ w, ord' w = e w * ord (below w))
    (ram : ∀ w, 0 < ord (below w) → 2 ≤ e w) (w : W) : ord' w ≠ 1 := by
  rw [law w]
  by_cases hz : ord (below w) = 0
  · simp [hz]
  have he := ram w (Nat.pos_of_ne_zero hz)
  have h := Nat.mul_le_mul he (Nat.pos_of_ne_zero hz)
  omega

theorem commonIterate {X : Type*} (f g : X → X) (x y : X) {i j r s : ℕ}
    (h : f^[r] = g^[s]) (hit : f^[i] x = g^[j] y) (k : ℕ) :
    f^[r*k+i] x = g^[s*k+j] y := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_mul, Function.iterate_mul, h, hit]

theorem interpolation {K : Type*} [Field K] (A B C D : Polynomial K) (d e : ℕ)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (hC : C.natDegree ≤ e) (hD : D.natDegree ≤ e)
    (s : Finset K) (h : d+e < s.card)
    (eval : ∀ x ∈ s, A.eval x * D.eval x = B.eval x * C.eval x) :
    A*D = B*C := by
  have hd : (A*D).natDegree ≤ d+e :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hA hD)
  have hc : (B*C).natDegree ≤ d+e :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hB hC)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : s => x.val)
    Subtype.val_injective
  · intro x
    simp only [Polynomial.eval_mul]
    exact eval x x.property
  · simpa using lt_of_le_of_lt (max_le hd hc) h

def numerator (x : ℤ) := 516589351796479*x^2 + 229591771840768*x - 282574488338432
def denominator (x : ℤ) := 514*x^2 - 2207613201452*x + 565156842033103
def Edge (x y : ℤ) : Prop := denominator x ≠ 0 ∧ numerator x = y * denominator x

theorem skippedIndices :
    Edge 2 4 ∧ Edge 4 16 ∧ Edge 16 256 ∧ Edge 256 (2^32) ∧ Edge (2^32) (2^64) ∧
      ¬ Edge 256 (2^16) := by
  norm_num [Edge, numerator, denominator]

theorem nonzeroResultant :
    let a : ℤ := 516589351796479
    let b : ℤ := 229591771840768
    let c : ℤ := -282574488338432
    let d : ℤ := 514
    let e : ℤ := -2207613201452
    let f : ℤ := 565156842033103
    (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e) ≠ 0 := by
  norm_num

theorem criticalCycles :
    (fun x : ℤ => x^2-1)^[2] 0 = 0 ∧
    (fun x : ℤ => x^2-2)^[2] 0 = 2 ∧ (2 : ℤ)^2-2 = 2 := by
  decide

end UniformDynamicalOrbits.Obstructions

#print axioms UniformDynamicalOrbits.Obstructions.exactHit
#print axioms UniformDynamicalOrbits.Obstructions.powerIterate
#print axioms UniformDynamicalOrbits.Obstructions.exceptionalPower
#print axioms UniformDynamicalOrbits.Obstructions.squareFibre
#print axioms UniformDynamicalOrbits.Obstructions.extensionKillsSimple
#print axioms UniformDynamicalOrbits.Obstructions.commonIterate
#print axioms UniformDynamicalOrbits.Obstructions.interpolation
#print axioms UniformDynamicalOrbits.Obstructions.skippedIndices
#print axioms UniformDynamicalOrbits.Obstructions.nonzeroResultant
#print axioms UniformDynamicalOrbits.Obstructions.criticalCycles
