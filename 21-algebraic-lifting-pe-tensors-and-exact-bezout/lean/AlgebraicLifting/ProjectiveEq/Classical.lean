import AlgebraicLifting.ProjectiveEq.Equality
import AlgebraicLifting.MixedVolume.BlockExamples

/-! The single projective space and two projective lines. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Finset

variable {ι γ K : Type} [Field K]

theorem unit_homogeneous {p : MvPolynomial γ K} {d : ℕ} (t : γ → Unit) :
    BlockHomogeneous t (fun _ => d) p ↔ p.IsHomogeneous d := by
  have he (j : Unit) : blockWeight t j = 1 := funext fun i =>
    ite_eq_left (Subsingleton.elim (t i) j)
  constructor
  · intro h
    have hh := h ()
    rw [he] at hh
    exact hh
  intro h j
  rw [he]
  exact h

theorem homogeneous_family {f : ι → MvPolynomial (Unit ⊕ ι) K} {d : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (i : ι) :
    BlockHomogeneous (Sum.elim id (fun _ : ι => ())) (fun _ => d i) (f i) :=
  (unit_homogeneous _).mpr (hf i)

theorem projective_zero_iff {f : ι → MvPolynomial (Unit ⊕ ι) K} {x : Unit ⊕ ι → K} :
    IsProjectiveZero (fun _ : ι => ()) f x ↔ x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  unfold IsProjectiveZero
  apply and_congr_left'
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := h ()
    exact Function.ne_iff.mpr ⟨i,hi⟩
  intro h j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨i,Subsingleton.elim ..,hi⟩

section Single

variable [Fintype ι] {f : ι → MvPolynomial (Unit ⊕ ι) K} {d : ι → ℕ}
  {a : Unit ⊕ ι → K}

/-- The coordinate expression for an arbitrary linear functional. -/
def linearForm (a : Unit ⊕ ι → K) : MvPolynomial (Unit ⊕ ι) K :=
  blockForm (Sum.elim id (fun _ : ι => ())) a ()

theorem eval_linearForm (a x : Unit ⊕ ι → K) : eval x (linearForm a) = ∑ i, a i * x i := by
  simp [linearForm,eval_blockForm,chartSum,blockWeight]

theorem linearForm_homogeneous (a : Unit ⊕ ι → K) : (linearForm a).IsHomogeneous 1 := by
  let t := Sum.elim id (fun _ : ι => ())
  apply (unit_homogeneous t).mp
  have he : (fun _ : Unit => 1) = (Pi.single () 1 : Unit → ℕ) := by ext; simp
  rw [he]
  exact form_homogeneous _ _ _

theorem covers_iff_no_root :
    Covers (fun _ : ι => ()) f a ↔
      ¬∃ x : Unit ⊕ ι → K, x ≠ 0 ∧ ∀ i, eval x (Sum.elim (fun _ : Unit => linearForm a) f i) = 0 := by
  constructor
  · rintro ha ⟨x,hx,hz⟩
    have h := ha x (projective_zero_iff.mpr ⟨hx,fun i => hz (.inr i)⟩) ()
    exact h ((eval_blockForm _ _ _ _).symm.trans (hz (.inl ())))
  intro hn x hx j he
  obtain ⟨hx',hf⟩ := projective_zero_iff.mp hx
  apply hn
  refine ⟨x,hx',?_⟩
  rintro (u|i)
  · exact (eval_blockForm _ _ _ _).trans he
  exact hf i

theorem single_coefficient (d : ι → ℕ) :
    multihomCoeff (fun _ : ι => ()) (fun i _ => d i) = ∏ i, d i := by
  classical
  rw [multihomCoeff_assignments,Fintype.sum_unique,
    show (default : ι → Unit) = (fun _ => ()) from Subsingleton.elim ..,ite_eq_left rfl]

variable [IsAlgClosed K]

theorem finite_iff_avoiding_form (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    Finite (ZeroLocus (fun _ : ι => ()) f) ↔
      ∃ a : Unit ⊕ ι → K, ¬∃ x : Unit ⊕ ι → K, x ≠ 0 ∧
        ∀ i, eval x (Sum.elim (fun _ : Unit => linearForm a) f i) = 0 := by
  rw [finite_iff_chart (homogeneous_family hf)]
  exact exists_congr fun _ => covers_iff_no_root

theorem projective_bezout_eq (hf : ∀ i, (f i).IsHomogeneous (d i))
    (h : Finite (ZeroLocus (fun _ : ι => ()) f))
    (Z : Finset (IsolatedPoint (fun _ : ι => ()) f)) (hZ : ∀ p, p ∈ Z) :
    ∑ p ∈ Z, pointLength (homogeneous_family hf) p = ∏ i, d i :=
  (multiprojective_bezout_eq (homogeneous_family hf) h Z hZ).trans (single_coefficient d)

theorem projective_bezout_all (hf : ∀ i, (f i).IsHomogeneous (d i))
    (h : Finite (ZeroLocus (fun _ : ι => ()) f)) :
    ∃ Z : Finset (IsolatedPoint (fun _ : ι => ()) f), (∀ p, p ∈ Z) ∧
      ∑ p ∈ Z, pointLength (homogeneous_family hf) p = ∏ i, d i := by
  obtain ⟨Z,hZ,hm⟩ := multiprojective_bezout_all (homogeneous_family hf) h
  exact ⟨Z,hZ,hm.trans (single_coefficient d)⟩

end Single

theorem bidegree_coefficient (d : Fin 2 → Fin 2 → ℕ) :
    multihomCoeff id d = d 0 0 * d 1 1 + d 0 1 * d 1 0 := by
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have he := DFunLike.congr_fun h 0
    simp at he
  have he : (univ : Finset (Equiv.Perm (Fin 2))) = {1,Equiv.swap 0 1} := by
    symm
    apply eq_univ_of_card
    rw [card_pair hn,Fintype.card_perm,Fintype.card_fin]
    rfl
  rw [multihomCoeff_permanent,Matrix.permanent,he,sum_insert (notMem_singleton.mpr hn),sum_singleton]
  simp [Fin.prod_univ_two,mul_comm]

theorem biprojective_bezout_eq [IsAlgClosed K]
    {f : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) K} {d : Fin 2 → Fin 2 → ℕ}
    (hf : ∀ i, BlockHomogeneous (Sum.elim id id) (d i) (f i))
    (h : Finite (ZeroLocus id f))
    (Z : Finset (IsolatedPoint id f)) (hZ : ∀ p, p ∈ Z) :
    ∑ p ∈ Z, pointLength hf p = d 0 0 * d 1 1 + d 0 1 * d 1 0 :=
  (multiprojective_bezout_eq hf h Z hZ).trans (bidegree_coefficient d)

end AlgebraicLifting.ProjectiveEq
