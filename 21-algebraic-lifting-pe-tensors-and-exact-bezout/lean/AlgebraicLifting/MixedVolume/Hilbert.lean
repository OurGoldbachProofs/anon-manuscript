import AlgebraicLifting.MixedVolume.Perturbation
import AlgebraicLifting.MixedVolume.RowDimension
import AlgebraicLifting.MixedVolume.VolumeInteger

/-! # Successive high-degree differences and integrality

The shifts below convert a backward difference of the quotient
dimension into a forward difference of the lattice count. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Finset

variable {ι K L : Type} [Field K] [Field L] [Fintype ι]
  {P : ι → Poly ι} {B : Set (ι → ℝ)}

theorem space_finite (K : Type) [Field K] (P : ι → Poly ι)
    (hc : IsCompact B) (n : ι →₀ ℕ) : FiniteDimensional K (space K P B n) :=
  finite_slice K (cell_compact P hc n)

def Annuls (J : Family ι L) (x : ι → L) : Prop := ∀ n, ∀ p ∈ J n, eval x p = 0

omit [Fintype ι] in
theorem Annuls.extend {J : Family ι L} {x : ι → L} (hx : Annuls J x)
    (W : Family ι L) (i : ι) {u : MvPolynomial ι L} (hu : eval x u = 0) :
    Annuls (addRow W J i u) x := by
  intro n p hp
  refine addRow_induction hp (C := fun _ p => eval x p = 0) hx ?_
  intro k q hq r _
  rw [map_add,map_mul,hu,zero_mul,add_zero]
  exact hx _ _ hq

/-- Joint choice of the perturbations and the resulting relations.
The field L is fixed for the entire construction. -/
theorem hilbert_difference [Infinite K] (e : K →+* L) {t : L} (ht : t ≠ 0)
    (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (f : ι → MvPolynomial ι L) (hf : ∀ i, f i ∈ slice L (P i).body) (s : Finset ι) :
    ∃ (g : ι → MvPolynomial ι K) (J : Family ι L) (a : ι →₀ ℕ),
      (∀ i, OnVertices (P i) (g i)) ∧ Stable P J ∧ J ≤ space L P B ∧
      (∀ x : ι → L, (∀ i ∈ s, eval x (perturb e t (f i) (g i)) = 0) → Annuls J x) ∧
      ∀ n ≥ a, (dimension (space L P B) J (n + ∑ i ∈ s, step i) : ℝ) =
        diff s (fun k => (latticeCount (cell P B k) : ℝ)) n := by
  classical
  let W := space L P B
  have hw := stable_space L P B
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => ⊥,0,by simp [OnVertices],?_,fun _ => bot_le,?_,?_⟩
    · intro i g _ n p hp
      simp_all only [Submodule.mem_bot,mul_zero]
    · intro x _ n p hp
      simp only [Submodule.mem_bot] at hp
      rw [hp,map_zero]
    · intro n _
      rw [sum_empty,add_zero,diff_empty,dimension,space,slice_rank]
      simp
  | @insert i s hi ih =>
    obtain ⟨g,J,a,hg,hj,hle,hx,hr⟩ := ih
    obtain ⟨u,hu,N,hN⟩ := regular_perturbation e ht hc hb hj hle i (f i) (hf i)
    let G := Function.update g i u
    let F := perturb e t (f i) u
    have hF : F ∈ slice L (P i).body := perturb_mem e t (hf i) hu.mem
    refine ⟨G,addRow W J i F,a + Finsupp.single i N,?_,hw.extend hj i F,
      hw.addRow_le hle hF,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j; simpa [G] using hu
      simpa [G,h] using hg j
    · intro x hx'
      have h : Annuls J x := hx x fun j hjs => by
        have hne : j ≠ i := fun h => hi (h ▸ hjs)
        simpa [G,hne] using hx' j (mem_insert_of_mem hjs)
      exact h.extend W i (by simpa [G,F] using hx' i (mem_insert_self _ _))
    · intro n hn
      have ha : a ≤ n := le_self_add.trans hn
      let k := n + ∑ j ∈ s, step j
      have hk : N ≤ k i :=
        Finsupp.single_le_iff.mp (le_add_self.trans (hn.trans le_self_add))
      have he := congrArg (Nat.cast : ℕ → ℝ) (dimension_row hw hj hle (space_finite L P hc)
        hF (hN k hk))
      rw [Nat.cast_add] at he
      rw [diff_insert hi,← hr (n+step i) (ha.trans le_self_add),← hr n ha,
        sum_insert hi,← add_assoc,add_right_comm n]
      exact eq_sub_of_add_eq he

/-- A further generic row, independently for each direction, shows the
Hilbert function of any such quotient is eventually nondecreasing. -/
theorem dimension_increasing [Infinite L] (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    {J : Family ι L} (hj : Stable P J) (hle : J ≤ space L P B) :
    ∃ a : ι →₀ ℕ, ∀ n ≥ a, ∀ i, dimension (space L P B) J n ≤
      dimension (space L P B) J (n + step i) := by
  have H (i : ι) : ∃ N : ℕ, ∀ n : ι →₀ ℕ, N ≤ n i →
      dimension (space L P B) J n ≤ dimension (space L P B) J (n + step i) := by
    obtain ⟨u,hu,N,hN⟩ := regular_perturbation (RingHom.id L) one_ne_zero hc hb hj hle i 0
      (Submodule.zero_mem _)
    exact ⟨N,fun n hn => dimension_mono (stable_space _ _ _) hj hle (space_finite L P hc)
      (perturb_mem _ _ (Submodule.zero_mem _) hu.mem) (hN n hn)⟩
  choose N hN using H
  refine ⟨Finsupp.equivFunOnFinite.symm N,fun n hn i => hN i n ?_⟩
  simpa using hn i

/-- Lattice normalization and nonnegativity, including lower dimensional
summands and dimension zero. -/
theorem mixedVolume_integer (P : ι → Poly ι) :
    ∃ c : ℕ, mixedVolume (fun i => (P i).body) = (c : ℝ) := by
  let B : Set (ι → ℝ) := {0}
  have hc : IsCompact B := isCompact_singleton
  have hb : B ⊆ Set.Ici 0 := Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)
  obtain ⟨_,J,a,_,hj,hle,_,he⟩ := hilbert_difference (RingHom.id ℚ) one_ne_zero hc hb
    (fun _ : ι => 0) (P := P) (fun _ => Submodule.zero_mem _) univ
  obtain ⟨b,hm⟩ := dimension_increasing hc hb hj hle
  let u := ∑ i : ι, step i
  refine mv_integer_of_diff P B hc ⟨0,by simp [embed,B,funext_iff]⟩ (a+b)
    (fun n => dimension (space ℚ P B) J (n+u)) (fun n hn => he n (le_self_add.trans hn)) ?_
  intro n hn i
  rw [add_right_comm n (step i)]
  exact hm _ (le_add_self.trans (hn.trans le_self_add)) i

theorem mixedVolume_nonneg (P : ι → Poly ι) : 0 ≤ mixedVolume (fun i => (P i).body) := by
  obtain ⟨c,h⟩ := mixedVolume_integer P
  rw [h]
  positivity

end AlgebraicLifting.MixedVolume
