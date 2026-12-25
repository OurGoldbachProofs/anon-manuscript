import GraphMatroidCore.Torsion

namespace GraphMatroid
open AddAction Function Finset

variable {A E Q V : Type*} [AddCommGroup A] [Finite A] [Finite E] [Finite Q]
  [AddAction A E]

/-- The fibres of o are the orbits on edges of the subgroup H. -/
def OrbitMap (H : AddSubgroup A) (o : E → Q) : Prop :=
  Surjective o ∧ ∀ i j, o i = o j ↔ ∃ a ∈ H, a +ᵥ i = j

omit [Finite Q] in
theorem orbitCompression (H : AddSubgroup A) (least : ∀ K : AddSubgroup A, K ≠ ⊥ → H ≤ K)
    (o : E → Q) (ho : OrbitMap H o) (P : (E → Bool) → Prop)
    (stable : ∀ (a : A) f, P f → P (fun i => f (a +ᵥ i))) :
    ∃ k : ℕ, Nat.card {f // P f} =
      Nat.card {b : Q → Bool // P (b ∘ o)} + k * Nat.card A := by
  let X := {f // P f}
  let _ : AddAction A X := {
    vadd := fun a f => ⟨_, stable a _ f.property⟩
    zero_vadd := fun f => Subtype.ext (funext fun i => congrArg f.val (zero_vadd A i))
    add_vadd := fun a b f => Subtype.ext (funext fun i =>
      congrArg f.val (by rw [add_comm, add_vadd])) }
  let Y := {f : X // H ≤ stabilizer A f}
  let Z := {b : Q → Bool // P (b ∘ o)}
  let lift : Z → Y := fun b => ⟨⟨_, b.property⟩, by
    intro a ha
    apply mem_stabilizer_iff.mpr
    apply Subtype.ext
    funext i
    exact congrArg b.val ((ho.2 i _).mpr ⟨a, ha, rfl⟩).symm⟩
  have hbij : Bijective lift := by
    constructor
    · intro b c h
      apply Subtype.ext
      funext q
      obtain ⟨i, rfl⟩ := ho.1 q
      exact congrArg (fun f : Y => f.val.val i) h
    · intro f
      let b : Q → Bool := fun q => f.val.val (ho.1 q).choose
      have eq : b ∘ o = f.val.val := by
        funext i
        obtain ⟨a, ha, h⟩ := (ho.2 i _).mp (ho.1 (o i)).choose_spec.symm
        change f.val.val (ho.1 (o i)).choose = _
        rw [← h]
        exact congrArg (fun g : X => g.val i) (show a +ᵥ f.val = f.val from f.property ha)
      exact ⟨⟨b, eq.symm ▸ f.val.property⟩, Subtype.ext (Subtype.ext eq)⟩
  obtain ⟨k, hk⟩ := outsideFixed (A := X) H least
  refine ⟨k, ?_⟩
  rw [splitCount X (fun x => H ≤ stabilizer A x), hk,
    Nat.card_congr (Equiv.ofBijective lift hbij), mul_comm]

variable [Fintype E]

/-- Incidence multiplicities and arbitrary lower and upper quotas. -/
def load (B : V → E → ℕ) (f : E → Bool) (v : V) :=
  ∑ i, if f i then B v i else 0

def quotas (B : V → E → ℕ) (lo hi : V → ℕ) (f : E → Bool) : Prop :=
  ∀ v, lo v ≤ load B f v ∧ load B f v ≤ hi v

omit [Finite A] [Finite E] in
theorem quotaStable (B : V → E → ℕ) (lo hi : V → ℕ) [AddAction A V]
    (inv : ∀ (a : A) v i, B (a +ᵥ v) (a +ᵥ i) = B v i)
    (bd : ∀ (a : A) v, lo (a +ᵥ v) = lo v ∧ hi (a +ᵥ v) = hi v)
    (a : A) f (h : quotas B lo hi f) : quotas B lo hi (fun i => f (a +ᵥ i)) := by
  intro v
  have e : load B (fun i => f (a +ᵥ i)) v = load B f (a +ᵥ v) := by
    unfold load
    rw [← Equiv.sum_comp (AddAction.toPerm a : Equiv.Perm E)
      (fun i => if f i then B (a +ᵥ v) i else 0)]
    apply sum_congr rfl
    intro i _
    change _ = if f (a +ᵥ i) then B (a +ᵥ v) (a +ᵥ i) else 0
    rw [inv]
  rw [e, ← (bd a v).1, ← (bd a v).2]
  exact h _

variable [Fintype Q] [DecidableEq Q]

def contracted (o : E → Q) (B : V → E → ℕ) (v : V) (q : Q) :=
  ∑ i with o i = q, B v i

omit [Finite E] [Finite Q] in
theorem contractLoad (o : E → Q) (B : V → E → ℕ) (b : Q → Bool) (v : V) :
    load B (b ∘ o) v = load (contracted o B) b v := by
  unfold load
  rw [← sum_fiberwise univ o (fun i => if (b ∘ o) i then B v i else 0)]
  apply sum_congr rfl
  intro q _
  unfold contracted
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro i hi
  simp only [comp_apply, (mem_filter.mp hi).2]

omit [Finite E] [Finite Q] in
theorem quotaCount [IsAddCyclic A] {p e : ℕ} (hp : p.Prime) (hg : Nat.card A = p ^ e)
    (o : E → Q) (ho : OrbitMap (torsion A p) o)
    (B : V → E → ℕ) (lo hi : V → ℕ) [AddAction A V]
    (inv : ∀ (a : A) v i, B (a +ᵥ v) (a +ᵥ i) = B v i)
    (bd : ∀ (a : A) v, lo (a +ᵥ v) = lo v ∧ hi (a +ᵥ v) = hi v) :
    ∃ k : ℕ, Nat.card {f // quotas B lo hi f} =
      Nat.card {b // quotas (contracted o B) lo hi b} + k * p ^ e := by
  have h := orbitCompression _ (torsionMinimal hp hg) o ho _ (quotaStable B lo hi inv bd)
  simpa only [hg, quotas, contractLoad] using h

end GraphMatroid
