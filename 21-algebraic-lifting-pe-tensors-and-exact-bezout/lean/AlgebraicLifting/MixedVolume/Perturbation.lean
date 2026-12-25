import AlgebraicLifting.MixedVolume.GenericRow

/-! # Vertex perturbations with coefficients in the ground field

Even if the exceptional spaces are defined over a larger field, a line
in a ground-field direction meets each transverse space at most once. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Filter

variable {ι K L : Type} [Field K] [Field L]

def perturb (e : K →+* L) (t : L) (f : MvPolynomial ι L) (g : MvPolynomial ι K) :=
  f + t • MvPolynomial.map e g

theorem map_slice (e : K →+* L) {Q : Set (ι → ℝ)} {f : MvPolynomial ι K}
    (h : f ∈ slice K Q) : MvPolynomial.map e f ∈ slice L Q :=
  mem_slice.mpr fun _ hm => mem_slice.mp h _ (support_map_subset e f hm)

theorem perturb_mem (e : K →+* L) (t : L) {Q : Set (ι → ℝ)} {f : MvPolynomial ι L} {g : MvPolynomial ι K}
    (hf : f ∈ slice L Q) (hg : g ∈ slice K Q) : perturb e t f g ∈ slice L Q :=
  (slice L Q).add_mem hf ((slice L Q).smul_mem _ (map_slice e hg))

omit [Field K] in
theorem line_avoid {E : Type} [AddCommGroup E] [Module L E]
    (D : Submodule L E) (p x : E) (a : K → L) (ha : Function.Injective a)
    (h : p ∉ D ∨ x ∉ D) : ∀ᶠ c in cofinite, p + a c • x ∉ D := by
  by_cases hx : x ∈ D
  · exact Eventually.of_forall (fun c he => h.resolve_right (not_not.mpr hx)
      ((D.add_mem_iff_left (D.smul_mem (a c) hx)).mp he))
  rw [eventually_cofinite]
  apply Set.Subsingleton.finite
  intro c hc d hd
  by_contra hn
  have H := D.sub_mem (not_not.mp hc) (not_not.mp hd)
  rw [add_sub_add_left_eq_sub,← sub_smul] at H
  exact hx ((D.smul_mem_iff (sub_ne_zero.mpr (ha.ne hn))).mp H)

def OnVertices (P : Poly ι) (g : MvPolynomial ι K) : Prop :=
  ∀ m ∈ g.support, (m : ι → ℕ) ∈ P.verts

theorem OnVertices.mem {P : Poly ι} {g : MvPolynomial ι K} (hg : OnVertices P g) :
    g ∈ slice K P.body := mem_slice.mpr fun m hm => hull_mem (hg m hm)

variable [Fintype ι]

theorem OnVertices.extend {P : Poly ι} {g : MvPolynomial ι K} (h : OnVertices P g)
    (c : K) {v : ι → ℕ} (hv : v ∈ P.verts) : OnVertices P (g + c • atom K v) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with hm | hm
  · exact h m hm
  simp only [atom,Core.term,smul_monomial] at hm
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  simpa using hv

theorem choose_perturbation [Infinite K] (e : K →+* L) {t : L} (ht : t ≠ 0)
    (P : Poly ι) (f : MvPolynomial ι L) (T : Finset (Submodule L (MvPolynomial ι L)))
    (hT : ∀ D ∈ T, ∃ v ∈ P.verts, atom L v ∉ D) :
    ∃ g : MvPolynomial ι K, OnVertices P g ∧ ∀ D ∈ T, perturb e t f g ∉ D := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp [OnVertices],by simp⟩
  | @insert D T hd ih =>
    obtain ⟨v,hv,hdv⟩ := hT D (Finset.mem_insert_self _ _)
    obtain ⟨g,hg,h⟩ := ih fun E he => hT E (Finset.mem_insert_of_mem he)
    let a (c : K) := t * e c
    have ha : Function.Injective a := (mul_right_injective₀ ht).comp e.injective
    have H : ∀ᶠ c in cofinite, ∀ E ∈ insert D T, perturb e t f g + a c • atom L v ∉ E := by
      apply (eventually_all_finset _).mpr
      intro E he
      apply line_avoid E _ _ _ ha
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Or.inr hdv
      exact Or.inl (h E he)
    obtain ⟨c,hc⟩ := H.exists
    refine ⟨g + c • atom K v,hg.extend c hv,?_⟩
    have e1 : MvPolynomial.map e (c • atom K v) = e c • atom L v := by
      simp [atom,Core.term,smul_monomial,map_monomial]
    rw [perturb,map_add,e1,smul_add,smul_smul,← add_assoc]
    exact hc

theorem regular_perturbation [Infinite K] (e : K →+* L) {t : L} (ht : t ≠ 0)
    {P : ι → Poly ι} {B : Set (ι → ℝ)} (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    {J : Family ι L} (hj : Stable P J) (hle : J ≤ space L P B)
    (i : ι) (f : MvPolynomial ι L) (hf : f ∈ slice L (P i).body) :
    ∃ g : MvPolynomial ι K, OnVertices (P i) g ∧
      FilterRegular (space L P B) J i (perturb e t f g) := by
  obtain ⟨T,hT,h⟩ := generic_row hc hb hj hle i
  obtain ⟨g,hg,ht'⟩ := choose_perturbation e ht (P i) f T hT
  exact ⟨g,hg,h _ (perturb_mem e t hf hg.mem) ht'⟩

end AlgebraicLifting.MixedVolume
