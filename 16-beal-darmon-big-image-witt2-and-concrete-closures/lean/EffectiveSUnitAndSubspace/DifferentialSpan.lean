import Mathlib
import EffectiveSUnitAndSubspace.OsculatingFlags

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.DifferentialSpan

/-! A derivative-stable proper span would give a constant linear equation.
Row reduction is expressed by pivot coordinates, without choosing an order on
the base field. The maps in D stand for all coordinate derivations. -/

variable {F B : Type*} [Field F] {n : ℕ}

def IsConstant (D : B → F → F) (u : F) : Prop := ∀ b, D b u = 0

def ConstantIndependent (D : B → F → F) (x : Fin n → F) : Prop :=
  ∀ c : Fin n → F, (∀ i, IsConstant D (c i)) → ∑ i, c i * x i = 0 → ∀ i, c i = 0

def PivotPresentation (V : Submodule F (Fin n → F)) (p : Finset (Fin n))
    (row : Fin n → Fin n → F) : Prop :=
  (∀ i ∈ p, row i ∈ V) ∧
  (∀ i ∈ p, ∀ j ∈ p, row i j = if i = j then 1 else 0) ∧
  (∀ z ∈ V, ∀ j, z j = ∑ i ∈ p, row i j * z i)

def StableUnder (D : B → F → F) (V : Submodule F (Fin n → F)) : Prop :=
  ∀ b z, z ∈ V → (fun i => D b (z i)) ∈ V

def Detects (V : Submodule F (Fin n → F)) (p : Finset (Fin n)) : Prop :=
  ∀ z ∈ V, (∀ i ∈ p, z i = 0) → z = 0

theorem minimal_coordinates (V : Submodule F (Fin n → F)) :
    ∃ p, Detects V p ∧ ∀ i ∈ p, ¬Detects V (p.erase i) := by
  classical
  let s := Finset.univ.filter (Detects V)
  have hs : Finset.univ ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z _ h => ?_⟩
    exact funext fun i => h i (Finset.mem_univ _)
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image s Finset.card ⟨_,hs⟩
  refine ⟨p,(Finset.mem_filter.mp hp).2,?_⟩
  intro i hi h
  exact (Finset.card_erase_lt_of_mem hi).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem coordinate_rows {V : Submodule F (Fin n → F)} {p : Finset (Fin n)}
    (detect : Detects V p) (minimal : ∀ i ∈ p, ¬Detects V (p.erase i)) :
    ∃ row : Fin n → Fin n → F, (∀ i ∈ p, row i ∈ V) ∧
      ∀ i ∈ p, ∀ j ∈ p, row i j = if i = j then 1 else 0 := by
  have rowAt (i : Fin n) : ∃ x ∈ V, i ∈ p →
      ∀ j ∈ p, x j = if i = j then 1 else 0 := by
    by_cases hi : i ∈ p
    · have hn := minimal i hi
      unfold Detects at hn
      push Not at hn
      obtain ⟨z,hz,zero,ne⟩ := hn
      have nzi : z i ≠ 0 := by
        intro he
        apply ne
        refine detect z hz fun j hj => ?_
        by_cases h : j = i
        · exact h ▸ he
        · exact zero j (Finset.mem_erase.mpr ⟨h,hj⟩)
      refine ⟨(z i)⁻¹ • z,V.smul_mem _ hz,fun _ j hj => ?_⟩
      by_cases h : i = j
      · subst j
        simp [nzi]
      · simp [h,zero j (Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩)]
    · exact ⟨0,V.zero_mem,fun h => (hi h).elim⟩
  choose row mem pivot using rowAt
  exact ⟨row,fun i _ => mem i,pivot⟩

theorem pivots_exist (V : Submodule F (Fin n → F)) (proper : V ≠ ⊤) :
    ∃ p row, PivotPresentation V p row ∧ ∃ j, j ∉ p := by
  obtain ⟨p,hp,hmin⟩ := minimal_coordinates V
  obtain ⟨row,mem,pivot⟩ := coordinate_rows hp hmin
  let project := fun z : Fin n → F => ∑ i ∈ p, z i • row i
  have inside (z : Fin n → F) : project z ∈ V :=
    V.sum_mem fun i hi => V.smul_mem (z i) (mem i hi)
  have agree (z : Fin n → F) (j : Fin n) (hj : j ∈ p) : project z j = z j := by
    simp only [project, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [pivot j hj j hj]
    · intro i hi he
      simp [pivot i hi j hj,he]
  refine ⟨p,row,⟨mem,pivot,?_⟩,?_⟩
  · intro z hz j
    have diff := hp (z - project z) (V.sub_mem hz (inside z)) fun i hi => by
      rw [Pi.sub_apply,agree z i hi,sub_self]
    have eq := congrFun (sub_eq_zero.mp diff) j
    simpa only [project, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using eq
  · by_contra! hall
    apply proper
    apply top_unique
    intro z _
    have eq : project z = z := funext fun i => agree z i (hall i)
    exact eq ▸ inside z

theorem pivot_constant {V : Submodule F (Fin n → F)}
    {p : Finset (Fin n)} {row : Fin n → Fin n → F}
    (basis : PivotPresentation V p row) {D : B → F → F}
    (vanish : ∀ b, D b 0 = 0 ∧ D b 1 = 0) (stable : StableUnder D V)
    {i : Fin n} (hi : i ∈ p) (j : Fin n) : IsConstant D (row i j) := by
  intro b
  have h := basis.2.2 _ (stable b _ (basis.1 i hi)) j
  refine h.trans (Finset.sum_eq_zero ?_)
  intro k hk
  rw [basis.2.1 i hi k hk]
  split <;> simp [vanish b]

theorem impossible_stall {V : Submodule F (Fin n → F)}
    {p : Finset (Fin n)} {row : Fin n → Fin n → F}
    (basis : PivotPresentation V p row) {D : B → F → F}
    (vanish : ∀ b, D b 0 = 0 ∧ D b 1 = 0)
    (sub : ∀ b a c, D b (a-c) = D b a - D b c)
    {x : Fin n → F} (indep : ConstantIndependent D x) (hx : x ∈ V)
    (stable : StableUnder D V) (j : Fin n) : j ∈ p := by
  by_contra outside
  let c : Fin n → F := fun i =>
    (if i = j then 1 else 0) - (if i ∈ p then row i j else 0)
  have hc (i : Fin n) : IsConstant D (c i) := by
    intro b
    have first : D b (if i = j then 1 else 0) = 0 := by
      split <;> simp [vanish b]
    have second : D b (if i ∈ p then row i j else 0) = 0 := by
      split
      · next hi => exact pivot_constant basis vanish stable hi j b
      · exact (vanish b).1
    simp only [c, sub, first, second, sub_self]
  have hz : ∑ i, c i * x i = 0 := by
    simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' _ j x, ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter]
    have eq : Finset.univ.filter (fun i => i ∈ p) = p := by ext; simp
    rw [eq, ← basis.2.2 x hx j, sub_self]
  have zero := indep c hc hz j
  simp [c,outside] at zero

theorem osculates {D : B → F → F}
    (vanish : ∀ b, D b 0 = 0 ∧ D b 1 = 0)
    (sub : ∀ b a c, D b (a-c) = D b a - D b c)
    (V : ℕ → Submodule F (Fin n → F)) (inc : Monotone V)
    (first : Module.finrank F (V 0) = 1)
    (step : ∀ k b z, z ∈ V k → (fun i => D b (z i)) ∈ V (k+1))
    {x : Fin n → F} (indep : ConstantIndependent D x) (hx : x ∈ V 0) :
    V (n-1) = ⊤ := by
  apply OsculatingFlags.full_flag V first _ inc
  intro k proper
  refine lt_of_le_of_ne (inc (Nat.le_succ k)) ?_
  intro eq
  obtain ⟨p,row,basis,j,hj⟩ := pivots_exist (V k) proper
  have stable : StableUnder D (V k) := by
    intro b z hz
    exact eq.symm ▸ step k b z hz
  exact hj (impossible_stall basis vanish sub indep (inc (Nat.zero_le k) hx) stable j)

end EffectiveSUnitAndSubspace.DifferentialSpan

#print axioms EffectiveSUnitAndSubspace.DifferentialSpan.minimal_coordinates
#print axioms EffectiveSUnitAndSubspace.DifferentialSpan.coordinate_rows
#print axioms EffectiveSUnitAndSubspace.DifferentialSpan.pivots_exist
#print axioms EffectiveSUnitAndSubspace.DifferentialSpan.pivot_constant
#print axioms EffectiveSUnitAndSubspace.DifferentialSpan.impossible_stall
#print axioms EffectiveSUnitAndSubspace.DifferentialSpan.osculates
