import TwistCompatibility.Genus2.Minors.LocalStep

noncomputable section
namespace TwistCompatibility.Genus2.Greedy
open Module Submodule LinearMap

variable {F A : Type} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (Γ : Submodule F A) (π : ∀ i, A →ₗ[F] V i)

/-- Γ already incorporates any fixed local conditions. The localization maps
need not be jointly injective. -/
def solution (X : ∀ i, Submodule F (V i)) :=
  Γ ⊓ ⨅ i, (X i).comap (π i)

def relax (X : ∀ i, Submodule F (V i)) (i : ι) :=
  Γ ⊓ ⨅ j, ⨅ _ : j ≠ i, (X j).comap (π j)

omit [FiniteDimensional F A] in
theorem impose_again (X Y : ∀ i, Submodule F (V i)) (i : ι) (he : ∀ j, j ≠ i → Y j = X j) :
    solution Γ π Y = relax Γ π X i ⊓ (Y i).comap (π i) := by
  ext x
  simp only [solution, relax, mem_inf, mem_iInf,mem_comap]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun j hj => by rw [← he j hj]; exact h j⟩, h i⟩
  · rintro ⟨⟨hx,h⟩,hi⟩
    refine ⟨hx, fun j => ?_⟩
    by_cases hj : j = i
    · subst j; exact hi
    rw [he j hj]
    exact h j hj

variable [Fintype ι] {B : ∀ i, LinearMap.BilinForm F (V i)}
    (recip : ∀ x ∈ Γ, ∀ y ∈ Γ, ∑ i, B i (π i x) (π i y) = 0)

include recip in
omit [FiniteDimensional F A] in
theorem local_isotropic (X : ∀ i, Submodule F (V i))
    (hi : ∀ i, X i ≤ (B i).orthogonal (X i)) (i : ι) :
    (relax Γ π X i).map (π i) ≤ (B i).orthogonal ((relax Γ π X i).map (π i)) := by
  rintro _ ⟨x,hx,rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  have h := recip y hy.1 x hx.1
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro j _ hj
    have h₁ : π j x ∈ X j := (mem_iInf _).mp ((mem_iInf _).mp hx.2 j) hj
    have h₂ : π j y ∈ X j := (mem_iInf _).mp ((mem_iInf _).mp hy.2 j) hj
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hi j h₁) _ h₂
  · simp

variable [∀ i, FiniteDimensional F (V i)] (D : ∀ i, Pair (B i))
    (nd : ∀ i, (B i).Nondegenerate) (refl : ∀ i, (B i).IsRefl)

def score (X : ∀ i, Submodule F (V i)) := finrank F (solution Γ π X)

include recip nd refl in
theorem restore (X : ∀ i, Submodule F (V i)) (hi : ∀ i, X i ≤ (B i).orthogonal (X i))
    (i : ι) (hk : (D i).common ≤ X i) :
    ∃ b, ∀ Y : ∀ j, Submodule F (V j), Y i = (D i).L b → (∀ j, j ≠ i → Y j = X j) →
      score Γ π Y ≤ score Γ π X + (D i).rank / 2 := by
  obtain ⟨b,hb⟩ := (D i).cost (nd i) (refl i) (local_isotropic Γ π recip X hi i)
  refine ⟨b,?_⟩
  intro Y h he
  unfold score
  rw [impose_again Γ π X Y i he, impose_again Γ π X X i (fun _ _ => rfl), h, impose, impose]
  have hm := finrank_mono (inf_le_inf (le_refl ((relax Γ π X i).map (π i))) hk)
  omega

omit [Fintype ι] in
def selected (z : ι → Bool) (i : ι) := (D i).L (z i)

variable [DecidableEq ι]

def stage (U : ∀ i, Submodule F (V i)) (s : Finset ι) (z : ι → Bool) (i : ι) :=
  if i ∈ s then selected D z i else U i

include recip nd refl in
theorem restore_set (U : ∀ i, Submodule F (V i)) (hi : ∀ i, U i ≤ (B i).orthogonal (U i))
    (hk : ∀ i, (D i).common ≤ U i) (s : Finset ι) :
    ∃ z, score Γ π (stage D U s z) ≤ score Γ π U + ∑ i ∈ s, (D i).rank / 2 := by
  induction s using Finset.induction_on with
  | empty =>
    have he (z) : stage D U ∅ z = U := by funext i; simp [stage]
    exact ⟨fun _ => false, by simp [he]⟩
  | @insert i s hs ih =>
    obtain ⟨z,hz⟩ := ih
    have h (j) : stage D U s z j ≤ (B j).orthogonal (stage D U s z j) := by
      by_cases hj : j ∈ s
      · simpa [stage,hj,selected] using (D j).isotropic (z j)
      · simpa [stage,hj] using hi j
    obtain ⟨b,hb⟩ := restore Γ π recip D nd refl _ h i (by simpa [stage,hs] using hk i)
    let z' := Function.update z i b
    have h' := hb (stage D U (insert i s) z')
      (by simp [stage,selected,z']) (fun j hj => by simp [stage,selected,z',hj])
    refine ⟨z', ?_⟩
    rw [Finset.sum_insert hs]
    omega

include recip nd refl in
omit [DecidableEq ι] in
/-- Choosing the smaller endpoint at each step costs at most the sum of
the local half-ranks, rounded down separately. -/
theorem greedy (U : ∀ i, Submodule F (V i)) (hi : ∀ i, U i ≤ (B i).orthogonal (U i))
    (hk : ∀ i, (D i).common ≤ U i) :
    ∃ z, score Γ π (selected D z) ≤ score Γ π U + ∑ i, (D i).rank / 2 := by
  classical
  have he (z) : stage D U Finset.univ z = selected D z := by funext i; simp [stage]
  simpa only [he] using restore_set Γ π recip D nd refl U hi hk Finset.univ

include recip nd refl in
omit [DecidableEq ι] in
/-- For ranks zero and one, starting from the common intersections yields
exact attainment of the forced kernel dimension. -/
theorem rank_one_exact (hr : ∀ i, (D i).rank ≤ 1) :
    IsLeast (Set.range fun z => score Γ π (selected D z))
      (score Γ π (fun i => (D i).common)) := by
  let X := fun i => (D i).common
  have hi (i) : X i ≤ (B i).orthogonal (X i) := by
    intro x hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
      LinearMap.BilinForm.mem_orthogonal_iff.mp ((D i).isotropic false ((D i).le false hx))
        y ((D i).le false hy)
  have hl (z) : score Γ π X ≤ score Γ π (selected D z) := by
    apply finrank_mono
    exact inf_le_inf_left _ (iInf_mono fun i => comap_mono ((D i).le (z i)))
  obtain ⟨z,hz⟩ := greedy Γ π recip D nd refl X hi (fun _ => le_rfl)
  have hf (i) : (D i).rank / 2 = 0 := Nat.div_eq_of_lt (by have := hr i; omega)
  simp only [hf, Finset.sum_const_zero, add_zero] at hz
  refine ⟨⟨z, hz.antisymm (hl z)⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact hl w

end TwistCompatibility.Genus2.Greedy
