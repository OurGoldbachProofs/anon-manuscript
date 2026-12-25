import AlgebraicLifting.MixedVolume.Slices

/-! # Finite generation over the vertex algebra

Use a polynomial in the degree labels with polynomial coefficients.
Extracting the label n gives exactly the nth piece of the family. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial

variable {ι K : Type} [Field K] [Fintype ι]

abbrev Tagged (ι K : Type) [Field K] := MvPolynomial ι (MvPolynomial ι K)

def vertex (K : Type) [Field K] (P : ι → Poly ι)
    (v : (i : ι) × (P i).verts) : Tagged ι K :=
  monomial (step v.1) (atom K v.2.val)

def vertexAlgebra (K : Type) [Field K] (P : ι → Poly ι) :
    Subalgebra K (Tagged ι K) := Algebra.adjoin K (Set.range (vertex K P))

instance vertex_noetherian (K : Type) [Field K] (P : ι → Poly ι) :
    IsNoetherianRing (vertexAlgebra K P) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.mpr
    ⟨_,Set.finite_range (vertex K P),rfl⟩)

variable {P : ι → Poly ι} {J L : Family ι K} {B : Set (ι → ℝ)}

theorem Stable.acts (h : Stable P J) {a : Tagged ι K} (ha : a ∈ vertexAlgebra K P) :
    ∀ p : Tagged ι K, (∀ n, p.coeff n ∈ J n) → ∀ n, (a * p).coeff n ∈ J n := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i,v,hv⟩,rfl⟩ := ha
    intro p hp n
    rw [vertex,coeff_monomial_mul']
    split
    · rename_i hn
      convert h i _ (atom_mem K (hull_mem hv)) _ _ (hp (n - step i)) using 2
      rw [tsub_add_cancel_of_le hn]
    · exact (J n).zero_mem
  | algebraMap r =>
    intro p hp n
    rw [← Algebra.smul_def,coeff_smul]
    exact (J n).smul_mem _ (hp _)
  | add a b ha hb ia ib =>
    intro p hp n
    rw [add_mul,AddMonoidAlgebra.coeff_add]
    exact (J n).add_mem (ia p hp n) (ib p hp n)
  | mul a b ha hb ia ib =>
    intro p hp n
    rw [mul_assoc]
    exact ia _ (ib p hp) n

def pack (h : Stable P J) : Submodule (vertexAlgebra K P) (Tagged ι K) where
  carrier := {p | ∀ n, p.coeff n ∈ J n}
  zero_mem' n := by rw [AddMonoidAlgebra.coeff_zero]; exact (J n).zero_mem
  add_mem' {p q} hp hq n := by rw [AddMonoidAlgebra.coeff_add]; exact (J n).add_mem (hp n) (hq n)
  smul_mem' a p hp := h.acts a.property p hp

theorem tag_mem (h : Stable P J) {n : ι →₀ ℕ} {p : MvPolynomial ι K} :
    monomial n p ∈ pack h ↔ p ∈ J n := by
  classical
  constructor
  · intro hp
    simpa [coeff_monomial] using hp n
  intro hp m
  rw [coeff_monomial]
  split
  · subst m; exact hp
  · exact (J m).zero_mem

theorem pack_le (h : Stable P J) (l : Stable P L) : pack h ≤ pack l ↔ J ≤ L := by
  constructor
  · exact fun he n _ hp => (tag_mem l).mp (he ((tag_mem h).mpr hp))
  exact fun he _ hp n => he n (hp n)

/-- Only finitely many labels survive subtraction. -/
def cutoff (P : ι → Poly ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (P i).verts.card)

def index (P : ι → Poly ι) (B : Set (ι → ℝ)) :=
  (n : Set.Iic (cutoff P)) × points (cell P B n.val)

theorem index_finite (P : ι → Poly ι) (hc : IsCompact B) : Finite (index P B) := by
  classical
  have : Finite (Set.Iic (cutoff P)) := by
    let f (n : Set.Iic (cutoff P)) : (i : ι) → Fin (cutoff P i + 1) := fun i =>
      ⟨n.val i,Nat.lt_succ_of_le (n.property i)⟩
    exact Finite.of_injective f (fun _ _ h => Subtype.ext
      (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))
  have (n : Set.Iic (cutoff P)) : Finite (points (cell P B n.val)) :=
    finite_points (cell_compact P hc n.val)
  unfold index
  infer_instance

def generator (K : Type) [Field K] (P : ι → Poly ι) (B : Set (ι → ℝ))
    (t : index P B) : Tagged ι K :=
  monomial t.1.val (Core.term t.2.val)

theorem split_label {n : ι →₀ ℕ} (hn : ¬ n ≤ cutoff P) :
    ∃ i k, n = k + step i ∧ (P i).verts.card ≤ k i := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, n i ≤ cutoff P i from hn)
  simp only [cutoff,Finsupp.equivFunOnFinite_symm_apply_apply,not_le] at hi
  refine ⟨i,n - step i,(pred_step (Nat.zero_lt_of_lt hi)).symm,?_⟩
  rw [Finsupp.tsub_apply,step,Finsupp.single_eq_same]
  omega

theorem generate_atom (K : Type) [Field K] (P : ι → Poly ι) (hb : B ⊆ Set.Ici 0)
    (n : ι →₀ ℕ) (x : ι → ℕ) (hx : embed x ∈ cell P B n) :
    monomial n (atom K x) ∈
      Submodule.span (vertexAlgebra K P) (Set.range (generator K P B)) := by
  classical
  induction n using WellFounded.induction (measure Finsupp.degree).wf generalizing x with
  | h n ih =>
    by_cases hn : n ≤ cutoff P
    · have hx' : Finsupp.equivFunOnFinite.symm x ∈ points (cell P B n) := by
        change embed (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm x)) ∈ cell P B n
        rwa [Equiv.apply_symm_apply]
      exact Submodule.subset_span ⟨⟨⟨n,hn⟩,⟨_,hx'⟩⟩,rfl⟩
    obtain ⟨i,k,rfl,hk⟩ := split_label hn
    obtain ⟨v,hv,a,ha,rfl⟩ := cell_peel P hb k i hk hx
    have ht : Finsupp.degree k < Finsupp.degree (k+step i) := by rw [step_degree]; omega
    let b : vertexAlgebra K P := ⟨vertex K P ⟨i,v,hv⟩,Algebra.subset_adjoin (Set.mem_range_self _)⟩
    have eq : monomial (k + step i) (atom K (a+v)) = b • monomial k (atom K a) := by
      change _ = monomial (step i) (atom K v) * monomial k (atom K a)
      rw [mul_comm,monomial_mul_monomial,atom_add]
    rw [eq]
    exact Submodule.smul_mem _ b (ih k ht a ha)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem module_finite (K : Type) [Field K] (P : ι → Poly ι) (hc : IsCompact B)
    (hb : B ⊆ Set.Ici 0) :
    Module.Finite (vertexAlgebra K P) (pack (stable_space K P B)) := by
  classical
  have := index_finite P hc
  let U := Submodule.span (vertexAlgebra K P) (Set.range (generator K P B))
  apply Module.Finite.iff_fg.mpr
  suffices U = pack (stable_space K P B) by rw [← this]; exact Submodule.fg_span (Set.finite_range _)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨n,_⟩,⟨e,he⟩⟩,rfl⟩
    exact (tag_mem _).mpr ((monomial_mem_restrictSupport K).mpr (Or.inl he))
  intro p hp
  rw [p.as_sum]
  refine U.sum_mem fun n _ => ?_
  have hr : monomial n (p.coeff n) ∈ U := by
    let T : Submodule K (MvPolynomial ι K) :=
      (U.restrictScalars K).comap
        ((monomial n : MvPolynomial ι K →ₗ[MvPolynomial ι K] Tagged ι K).restrictScalars K)
    exact (slice_le (J := T) (generate_atom K P hb n)) (hp n)
  exact hr

theorem finite_induction {A E : Type} [CommRing A] [AddCommGroup E] [Module A E]
    [IsNoetherianRing A] (W : Submodule A E) (hW : Module.Finite A W)
    {D : Submodule A W → Prop}
    (h : ∀ U, (∀ V, U < V → D V) → D U) (U : Submodule A W) : D U :=
  IsNoetherian.induction h U

/- Noetherian induction for families. The order comparison is piecewise
because the labels are independent polynomial variables. -/
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem graded_induction (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    {C : Family ι K → Prop}
    (up : ∀ J : Family ι K, Stable P J → J ≤ space K P B →
      (∀ L, Stable P L → L ≤ space K P B → J < L → C L) → C J)
    (hJ : Stable P J) (hj : J ≤ space K P B) : C J := by
  let W := pack (stable_space K P B)
  have : Module.Finite (vertexAlgebra K P) W := module_finite K P hc hb
  let T {J : Family ι K} (h : Stable P J) := (pack h).comap W.subtype
  have cmp {J L : Family ι K} (h : Stable P J) (l : Stable P L)
      (hj : J ≤ space K P B) (hl : L ≤ space K P B) :
      T h ≤ T l ↔ J ≤ L := by
    have h1 : pack h ≤ W := (pack_le h _).mpr hj
    have h2 : pack l ≤ W := (pack_le l _).mpr hl
    rw [show T h ≤ T l ↔ _ from Submodule.comap_subtype_le_iff,
      inf_eq_right.mpr h1,inf_eq_right.mpr h2,pack_le]
  suffices hh : ∀ U : Submodule (vertexAlgebra K P) W,
      ∀ L, ∀ h : Stable P L, L ≤ space K P B → T h = U → C L from hh _ J hJ hj rfl
  intro U
  refine finite_induction (A := ↥(vertexAlgebra K P)) (E := Tagged ι K) W this
    (D := fun U => ∀ L, ∀ h : Stable P L, L ≤ space K P B → T h = U → C L) ?_ U
  · intro U ih
    rintro L h hl rfl
    apply up L h hl
    intro L' h' hl' lt
    exact ih (T h') (lt_of_le_not_ge ((cmp h h' hl hl').mpr lt.le)
      (fun e => lt.not_ge ((cmp h' h hl' hl).mp e))) L' h' hl' rfl

end AlgebraicLifting.MixedVolume
