import AlgebraicLifting.ProjectiveEq.Equality

/-! Rectangular products with an arbitrary finite set of blocks.
Each block has one distinguished coordinate and one further coordinate
for each member of its fibre. The final equation has label `none`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]

abbrev Slot (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) :=
  {m : (β ⊕ ι) →₀ ℕ // ∀ j, Finsupp.weight (blockWeight (Sum.elim id τ) j) m = d i j}

variable {τ : ι → β} {d : Option ι → β → ℕ}

theorem slot_bound {i} (e : Slot τ d i) (u : β ⊕ ι) :
    e.val u ≤ d i (Sum.elim id τ u) := by
  rw [← e.property,blockWeight_sum]
  exact single_le_sum (f := fun k : {k // Sum.elim id τ k = Sum.elim id τ u} => e.val k)
    (fun _ _ => Nat.zero_le _) (mem_univ ⟨u,rfl⟩)

instance slotsFinite (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) :
    Fintype (Slot τ d i) := by
  classical
  let f : Slot τ d i → ∀ u : β ⊕ ι, Fin (d i (Sum.elim id τ u) + 1) :=
    fun e u => ⟨e.val u, Nat.lt_succ_of_le (slot_bound e u)⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (Finsupp.ext fun u => congrArg Fin.val (congrFun h u))

abbrev Index (τ : ι → β) (d : Option ι → β → ℕ) := Σ i, Slot τ d i
abbrev CoeffRing (τ : ι → β) (d : Option ι → β → ℕ) := MvPolynomial (Index τ d) ℤ

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

def term (i : Option ι) (e : Slot τ d i) (x : β ⊕ ι → R) : R :=
  ∏ a, x a ^ e.val a

def value (c : Index τ d → R) (i : Option ι) (x : β ⊕ ι → R) : R :=
  ∑ e : Slot τ d i, c ⟨i,e⟩ * term i e x

def form (c : Index τ d → R) (i : Option ι) : MvPolynomial (β ⊕ ι) R :=
  ∑ e : Slot τ d i, monomial e.val (c ⟨i,e⟩)

def Admissible (τ : ι → β) (x : β ⊕ ι → R) : Prop :=
  ∀ j, ∃ i, Sum.elim id τ i = j ∧ x i ≠ 0

theorem map_term (φ : R →+* S) (i : Option ι) (e : Slot τ d i) (x : β ⊕ ι → R) :
    φ (term i e x) = term i e (φ ∘ x) := by simp [term]

theorem map_value (φ : R →+* S) (c : Index τ d → R) (i : Option ι) (x : β ⊕ ι → R) :
    φ (value c i x) = value (φ ∘ c) i (φ ∘ x) := by simp [value,map_term]

theorem eval_form (c : Index τ d → R) (i : Option ι) (x : β ⊕ ι → R) :
    eval x (form c i) = value c i x := by
  simp only [form, map_sum, eval_monomial, Finsupp.prod_fintype _ (fun n k => x n ^ (k : ℕ)) (by simp), value, term]

theorem aeval_form [Algebra K R] (c : Index τ d → K) (i : Option ι) (x : β ⊕ ι → R) :
    aeval x (form c i) = value (algebraMap K R ∘ c) i x := by
  simp only [form, map_sum, aeval_monomial, Finsupp.prod_fintype _ (fun n k => x n ^ (k : ℕ)) (by simp), value, term,
    Function.comp_apply]

theorem homogeneous (c : Index τ d → K) (i : Option ι) :
    BlockHomogeneous (Sum.elim id τ) (d i) (form c i) := by
  intro j
  apply IsWeightedHomogeneous.sum
  intro e _
  exact isWeightedHomogeneous_monomial _ _ _ (e.property j)

def Meets (τ : ι → β) (d : Option ι → β → ℕ) : Prop :=
  0 < multihomCoeff τ (fun i => d (some i))

theorem meets_of_pos (hd : ∀ i j, 0 < d (some i) j) : Meets τ d := by
  classical
  unfold Meets
  rw [multihomCoeff_assignments]
  exact sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨τ, mem_univ _, by simp only [ite_true]; exact prod_pos fun i _ => hd i _⟩

def system (c : Index τ d → K) (i : ι) := form c (some i)

theorem system_homogeneous (c : Index τ d → K) (i : ι) :
    BlockHomogeneous (Sum.elim id τ) (d (some i)) (system c i) := homogeneous c _

theorem system_meets [IsAlgClosed K] (c : Index τ d → K) (hd : Meets τ d) :
    ∃ x : β ⊕ ι → K, Admissible τ x ∧ ∀ i : ι, value c (some i) x = 0 := by
  by_contra h
  have hn (x) (hx : IsProjectiveZero τ (system c) x) : False :=
    h ⟨x,hx.1,fun i => (eval_form c (some i) x).symm.trans (hx.2 i)⟩
  let : IsEmpty (ZeroLocus τ (system c)) := ⟨fun p => hn _ p.out.property⟩
  obtain ⟨Z,_,hz⟩ := multiprojective_bezout_all (system_homogeneous c) (τ := τ) inferInstance
  have he : Z = ∅ := eq_empty_of_forall_notMem fun p _ =>
    hn _ (zero_of_isolated (system_homogeneous c) p.out.property)
  rw [he,sum_empty] at hz
  exact hd.ne hz

/-- A corner of a product of simplices indexed by a section of the block map. -/
def corner (τ : ι → β) (d : Option ι → β → ℕ) (k : β → β ⊕ ι)
    (hk : ∀ j, Sum.elim id τ (k j) = j) (i : Option ι) : Slot τ d i :=
  ⟨∑ j, Finsupp.single (k j) (d i j),by
    intro j
    simp only [map_sum,Finsupp.weight_single,blockWeight,hk,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp⟩

theorem term_corner (x : β ⊕ ι → R) (k : β → β ⊕ ι)
    (hk : ∀ j, Sum.elim id τ (k j) = j) (hx : ∀ j, x (k j) = 1) (i : Option ι) :
    term i (corner τ d k hk i) x = 1 := by
  classical
  apply prod_eq_one
  intro a _
  by_cases he : ∃ j, k j = a
  · obtain ⟨j,rfl⟩ := he
    simp [hx]
  push Not at he
  simp [corner,Finsupp.finsetSum_apply,he]

def initial (τ : ι → β) (d : Option ι → β → ℕ) :=
  corner τ d Sum.inl (fun _ => rfl)

theorem term_initial (x : β ⊕ ι → R) (hx : ∀ j, x (.inl j) = 1) (i : Option ι) :
    term i (initial τ d i) x = 1 :=
  term_corner _ _ _ hx _

end AlgebraicLifting.MultiResultant
