import AlgebraicLifting.MixedVolume.Hilbert

/-! # Algebraically independent vertex coefficients

Start with one indeterminate per row and vertex. The finite avoidance
argument changes each indeterminate only by a ground-field constant.
Translation of a polynomial ring is invertible, so all coefficients
remain jointly algebraically independent. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Finset

variable {ι k K L α : Type} [Field k] [Field K] [Field L] [Algebra k K]

theorem independent_translate {u : α → K} (hu : AlgebraicIndependent k u) (c : α → k) :
    AlgebraicIndependent k (fun i => u i + algebraMap k K (c i)) := by
  let z (i : α) := (X i : MvPolynomial α k) + C (c i)
  let y (i : α) := (X i : MvPolynomial α k) - C (c i)
  have h : (aeval y).comp (aeval z) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [z,y]
  have hz : AlgebraicIndependent k z := by
    show Function.Injective (aeval z)
    intro p q he
    have d := congrArg (aeval y) he
    change ((aeval y).comp (aeval z)) p = ((aeval y).comp (aeval z)) q at d
    rwa [h] at d
  simpa only [z,map_add,aeval_X,aeval_C] using hu.aeval_of_algebraicIndependent hz

abbrev Parameters (P : ι → Poly ι) := (i : ι) × (P i).verts

variable [Fintype ι] {P : ι → Poly ι}

def vertexRow (u : Parameters P → K) (i : ι) : MvPolynomial ι K :=
  ∑ v : (P i).verts, u ⟨i,v⟩ • atom K v.val

theorem coeff_vertexRow (u : Parameters P → K) (i : ι) (v : (P i).verts) :
    (vertexRow u i).coeff (Finsupp.equivFunOnFinite.symm v.val) = u ⟨i,v⟩ := by
  classical
  rw [vertexRow,coeff_sum,sum_eq_single v]
  · simp [atom,Core.term,coeff_monomial]
  · intro w _ hw
    simp [atom,Core.term,coeff_monomial,Subtype.ext_iff.symm,hw]
  · simp

theorem vertexRow_support (u : Parameters P → K) (i : ι) :
    OnVertices (P i) (vertexRow u i) := by
  classical
  intro m hm
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  simp only [atom,Core.term,smul_monomial] at hv
  obtain rfl := mem_singleton.mp (support_monomial_subset hv)
  simp

def vertexCoeffs (P : ι → Poly ι) (g : ι → MvPolynomial ι K) (v : Parameters P) :=
  (g v.1).coeff (Finsupp.equivFunOnFinite.symm v.2.val)

theorem independent_vertex_rows {u : Parameters P → K} (hu : AlgebraicIndependent k u)
    (g : ι → MvPolynomial ι k) :
    AlgebraicIndependent k (vertexCoeffs P (fun i =>
      vertexRow u i + MvPolynomial.map (algebraMap k K) (g i))) := by
  have he : vertexCoeffs P (fun i => vertexRow u i + MvPolynomial.map (algebraMap k K) (g i)) =
      fun v => u v + algebraMap k K (vertexCoeffs P g v) := by
    funext v
    simp only [vertexCoeffs,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_map,coeff_vertexRow]
  rw [he]
  exact independent_translate hu _

theorem independent_difference [Infinite k] {u : Parameters P → K} (hu : AlgebraicIndependent k u)
    (e : K →+* L) {t : L} (ht : t ≠ 0) {B : Set (ι → ℝ)}
    (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (f : ι → MvPolynomial ι K) (hf : ∀ i, f i ∈ slice K (P i).body) :
    ∃ (g : ι → MvPolynomial ι K) (J : Family ι L) (a : ι →₀ ℕ),
      AlgebraicIndependent k (vertexCoeffs P g) ∧ (∀ i, OnVertices (P i) (g i)) ∧
      Stable P J ∧ J ≤ space L P B ∧
      (∀ x : ι → L, (∀ i, eval x (perturb e t (MvPolynomial.map e (f i)) (g i)) = 0) →
        Annuls J x) ∧
      ∀ n ≥ a, (dimension (space L P B) J (n + ∑ i, step i) : ℝ) =
        diff univ (fun d => (latticeCount (cell P B d) : ℝ)) n := by
  classical
  let F i := perturb e t (MvPolynomial.map e (f i)) (vertexRow u i)
  have hF (i) : F i ∈ slice L (P i).body :=
    perturb_mem _ _ (map_slice e (hf i)) (vertexRow_support u i).mem
  let j := algebraMap k K
  obtain ⟨g,J,a,hg,hs,hle,rel,eq⟩ := hilbert_difference (e.comp j) ht hc hb F hF univ
  refine ⟨_,J,a,independent_vertex_rows hu g,?_,hs,hle,?_,eq⟩
  · intro i m hm
    rcases mem_union.mp (support_add hm) with h | h
    · exact vertexRow_support u i m h
    exact hg i m (support_map_subset j (g i) h)
  intro x hx
  apply rel x
  intro i _
  simpa only [F,perturb,map_add,MvPolynomial.map_map,smul_add,add_assoc,j] using hx i

end AlgebraicLifting.MixedVolume
