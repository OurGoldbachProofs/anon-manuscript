module
public import EffectiveModularCurvesAndIsogenies.TorsionGenerators
public import EffectiveModularCurvesAndIsogenies.ModularIsogenyInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
theorem differential_variation {d n : ℕ} {h h' u v : ℝ}
    (L : DifferentialLengths d n h h' u v) :
    |h' - h| ≤ Real.log n / 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast L.fieldDegree
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith only [L.duality, L.pullback, L.dualEffective]
  · apply le_of_mul_le_mul_left _ hd
    linarith only [L.pullback, L.effective]

theorem elliptic_dual_lengths {d n : ℕ} {h h' u v : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (comp : u+v = d * Real.log n) (pull : d * (h'-h) = d * Real.log n / 2 - u) :
    |h' - h| ≤ Real.log n / 2 :=
  differential_variation (d:=d) (u:=u) (v:=v) ⟨hd,hn,hu,hv,comp,pull⟩

theorem determinant_composition {g d n : ℕ} (u v : ℝ)
    (comp : u + v = d * Real.log ((n : ℝ)^g)) :
    u + v = d * (g : ℝ) * Real.log n ∧ (1 < n → 1 < g → 0 < d → d * Real.log n < u + v) := by
  have h : u+v = d * (g : ℝ) * Real.log n := by rw [comp, Real.log_pow, mul_assoc]
  refine ⟨h, fun h₁ h₂ h₃ => ?_⟩
  rw [h]
  exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right (by positivity)
    (by exact_mod_cast h₂)) (Real.log_pos (by exact_mod_cast h₁))

def degreeCap (C κ d H : ℕ) := C * (H*d)^κ

variable {A : Type*} {rel : A → A → Prop} {deg : A → A → ℕ → Prop}
    {height : A → ℝ} {d C κ H g : ℕ}

theorem degree_cap (mw : MasserWustholz rel deg height d C κ) {a b : A}
    (hab : rel a b) (hH : 1 ≤ H) (ha : height a ≤ H) :
    ∃ n, 0 < n ∧ deg a b n ∧ n ≤ degreeCap C κ d H := by
  obtain ⟨n,hn,he,h⟩ := mw.bound a b hab
  refine ⟨n, hn, he, ?_⟩
  have h' : max 1 (height a) ≤ (H : ℝ) := max_le (by exact_mod_cast hH) ha
  have : (n : ℝ) ≤ C * ((H : ℝ)*d)^κ := by
    apply h.trans
    have hpos : 0 ≤ max 1 (height a) := le_trans zero_le_one (le_max_left _ _)
    gcongr
  unfold degreeCap
  exact_mod_cast this

/-- An isomorphism class is determined by the kernel of a chosen outgoing map.
    Invalid kernels need no interpretation. -/
theorem class_and_height (mw : MasserWustholz rel deg height d C κ) (a : A)
    (hH : 1 ≤ H) (ha : height a ≤ H)
    (lengths : ∀ b n, deg a b n → ∃ u v, DifferentialLengths d n (height a) (height b) u v)
    (quotient : ∀ n, KernelSpace (2*g) n → Option A)
    (realize : ∀ b n, deg a b n → ∃ S, quotient n S = some b) :
    {b | rel a b}.Finite ∧ {b | rel a b}.ncard ≤ classBound g (degreeCap C κ d H) ∧
    ∀ b, rel a b → |height b - height a| ≤ Real.log (degreeCap C κ d H) / 2 := by
  classical
  let B := degreeCap C κ d H
  let T := {b | rel a b}
  have : ∀ i : Fin B, Finite (KernelSpace (2*g) (i.val+1)) :=
    fun i => Finite.of_surjective _ (torsion_generators (2*g) (i.val+1))
  let decode (t : KernelPool (2*g) B) := quotient _ t.2
  have ex (b : T) : ∃ t, decode t = some b.val := by
    obtain ⟨n,hn,hdeg,hb⟩ := degree_cap mw b.property hH ha
    obtain ⟨S,hS⟩ := realize _ _ hdeg
    cases n with
    | zero => omega
    | succ k => exact ⟨⟨⟨k,hb⟩, S⟩, hS⟩
  choose code eq using ex
  have inj : Function.Injective code := by
    intro x y he
    exact Subtype.ext (Option.some.inj ((eq x).symm.trans ((congrArg decode he).trans (eq y))))
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective code inj), ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective code inj).trans (kernel_pool_bound g B)
  · intro b hb
    obtain ⟨n,hn,hdeg,hb'⟩ := degree_cap mw hb hH ha
    obtain ⟨u,v,L⟩ := lengths _ _ hdeg
    apply (differential_variation L).trans
    gcongr

#print axioms differential_variation
#print axioms elliptic_dual_lengths
#print axioms determinant_composition
#print axioms degree_cap
#print axioms class_and_height
end EffectiveModularCurvesAndIsogenies
