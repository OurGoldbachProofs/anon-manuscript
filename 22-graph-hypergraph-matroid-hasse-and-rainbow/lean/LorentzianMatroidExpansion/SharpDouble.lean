module
public import LorentzianMatroidExpansion.SharpCycle

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

variable {V U : Type}

def twins (T : V → V → V → ℕ) (x y z : Bool × V) : ℕ :=
  if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0

theorem twinsPure (T : V → V → V → ℕ) (h : TriangleWeights T) :
    TriangleWeights (twins T) := by
  obtain ⟨hp, hq, hd, hit⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    cases a <;> cases b <;> cases c <;> simp [twins, hp x y z]
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    simp [twins, hq x y z, and_comm]
  · intro x y
    simp [twins, hd]
  · rintro ⟨a,x⟩
    obtain ⟨y,z,hpos⟩ := hit x
    exact ⟨(a,y), (a,z), by simpa [twins] using hpos⟩

variable [Fintype V]

theorem twinsEdges (T : V → V → V → ℕ) (x y : Bool × V) :
    edge (twins T) x y = if x.1 = y.1 then edge T x.2 y.2 else 0 := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  cases a <;> cases b <;> simp [edge, Fintype.sum_prod_type, twins]

theorem twinsChart (T : V → V → V → ℕ) (x : Bool × V)
    (A : U → U → ℕ) (e : U → V) (h : LinkChart T x.2 A e) :
    LinkChart (twins T) x A (fun i => (x.1,e i)) := by
  obtain ⟨inj, surj, adj⟩ := h
  refine ⟨fun i j hij => inj i j (congrArg Prod.snd hij), ?_, ?_⟩
  · rintro ⟨b,y⟩
    rw [twinsEdges]
    by_cases hb : x.1 = b
    · simpa [hb] using surj y
    · simp [hb]
  · intro i j
    simp [twins, adj]

/-- The signed indicator of the two equal components. -/
def signCopy (x : Bool × V) : ℝ := if x.1 then 1 else -1

theorem twinsSecond [Nonempty V] (T : V → V → V → ℕ) (d : V → ℕ)
    (sym : ∀ x y, edge T x y = edge T y x)
    (deg : ∀ x, 0 < d x ∧ ∑ y, edge T x y = d x) :
    ExactSecond (edge (twins T)) (fun x => d x.2) 1 := by
  have symm : ∀ x y, edge (twins T) x y = edge (twins T) y x := by
    intro x y
    simp only [twinsEdges, eq_comm (a := x.1) (b := y.1), sym x.2 y.2]
  have degree : ∀ x, ∑ y, edge (twins T) x y = d x.2 := by
    rintro ⟨a,x⟩
    cases a <;> simp [Fintype.sum_prod_type, twinsEdges, (deg x).2]
  refine ⟨symm, fun i => ⟨(deg i.2).1, degree i⟩,
    fun f _ => unitBound _ _ symm degree f, signCopy, ?_, ?_, ?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨(true,v), by simp [signCopy]⟩
  · simp [mass, Fintype.sum_prod_type, signCopy]
  · rintro ⟨a,x⟩
    cases a <;> simp [act, Fintype.sum_prod_type, signCopy, twinsEdges,
      ← Nat.cast_sum, (deg x).2]

theorem torusTwins :
    TriangleWeights (twins torus) ∧
    (∀ x y : Fin 7, edge (twins torus) (true,x) (false,y) = 0) ∧
    (∀ x, LinkChart (twins torus) x hexagon (fun i => (x.1, around x.2 i))) ∧
    ExactSecond hexagon (fun _ => 2) (1/2) ∧
    ExactSecond (edge (twins torus)) (fun _ => 12) 1 ∧
    ((1/2 : ℝ)/(1-1/2) = 1) := by
  refine ⟨twinsPure torus torusPure, fun x y => by simp [twinsEdges],
    fun x => twinsChart _ _ _ _ (torusCharts x.2), hexSecond, ?_, by norm_num⟩
  refine twinsSecond torus (fun _ => 12) ?_ ?_
  · simp_rw [torusEdges]
    decide
  · simp_rw [torusEdges]
    decide

end

end LorentzianMatroidExpansion.Sharp
