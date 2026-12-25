import TwistCompatibility.Genus2.Local.StarGenerators

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

variable {I : Pairs} {n : Fin 3 → ℕ} {c : RootData} {ε : 𝔹}

theorem split_span_mem (hc : reversed c ε) (h : ∀ j ∈ I, collision c j)
    (hn : ∀ j ∈ I, 0 < n j) (a z : 𝔹) {v : V} (hv : v ∈ pairSpan (splitSet I (splitting c a) z)) :
    (v,0) ∈ envelope I n c (a+z) := by
  obtain ⟨x,hx,rfl⟩ := hv
  let inc := LinearMap.inl 𝔹 V V
  change inc (combine x) ∈ envelope I n c (a+z)
  rw [combine_apply,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  by_cases hi : i ∈ splitSet I (splitting c a) z
  · obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
    apply Submodule.smul_mem
    apply split_mem hc h hn hi
    have he : splitting c (a+z) i = splitting c a i + z := by unfold splitting; abel
    exact he.trans (CharTwo.add_eq_zero.mpr hz)
  · rw [hx i hi,zero_smul]
    exact Submodule.zero_mem _

theorem unit_remainder (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (a z : 𝔹) {u : V} (hu : u ∈ weil.orthogonal (pairSpan (splitSet I (splitting c a) z))) :
    u + rootMap c (a+z) u ∈ weil.orthogonal (pairSpan I) := by
  apply (perp_iff _ _).mpr
  intro i hi
  rw [map_add,pair_character hc (h i hi)]
  have he : splitting c (a+z) i = splitting c a i + z := by unfold splitting; abel
  rw [he]
  rcases binary_cases (splitting c a i + z) with hz|hz
  · have hy := (perp_iff _ _).mp hu i (Finset.mem_filter.mpr ⟨hi,CharTwo.add_eq_zero.mp hz⟩)
    rw [hy,mul_zero,zero_add]
  · rw [hz,one_mul,CharTwo.add_self_eq_zero]

theorem unit_le_envelope (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (a z : 𝔹) :
    unitL (depthBits I n) I (splitting c a) z ≤ envelope I n c (a+z) := by
  rintro ⟨v,u⟩ hp
  obtain ⟨hv,hu⟩ := (mem_unitSpace _ _ _).mp hp
  have hs := split_span_mem hc h hn a z hv
  have hf := fixed_mem n c (a+z) (unit_remainder hc h a z hu)
  have ht : torsion (depthBits I n) c 0 (a+z) u ∈ envelope I n c (a+z) :=
    Submodule.subset_span (Or.inl ⟨u,rfl⟩)
  have hh := (envelope I n c (a+z)).add_mem ((envelope I n c (a+z)).add_mem hs hf) ht
  simpa [torsion_apply,Prod.mk_add_mk,add_assoc,CharTwo.add_self_eq_zero] using hh

/-- Exact subspace of all formal signatures. Actual local images lying in this
space and of dimension four agree with it by unit_full. -/
theorem envelope_exact (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (a z : 𝔹) :
    envelope I n c (a+z) = unitL (depthBits I n) I (splitting c a) z :=
  le_antisymm (envelope_le hc h hn a z) (unit_le_envelope hc h hn a z)

/-- Branch generators alone suffice in odd coefficient valuation. In even
valuation include the norms of ordinary point profiles on degree-zero divisors. -/
def image (I : Pairs) (n : Fin 3 → ℕ) (c : RootData) (t a : 𝔹) : Submodule 𝔹 H :=
  (LinearMap.range (torsion (depthBits I n) c t a)) ⊔
    Submodule.span 𝔹 {x | t = 0 ∧ ∃ D : Divisor I n c a, D.image = x}

theorem image_ramified (I : Pairs) (n : Fin 3 → ℕ) (c : RootData) (a : 𝔹) :
    image I n c 1 a = ramifiedL (depthBits I n) c a := by
  simp [image,ramifiedL]

theorem image_unit (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (a z : 𝔹) :
    image I n c 0 (a+z) = unitL (depthBits I n) I (splitting c a) z := by
  rw [← envelope_exact hc h hn,image,envelope,Submodule.span_union]
  have hs (f : V →ₗ[𝔹] H) : Submodule.span 𝔹 (Set.range f) = f.range :=
    Submodule.span_eq f.range
  simp only [hs,true_and]
  rfl

theorem active_depth (h : ∀ i ∈ I, collision c i) (n : Fin 3 → ℕ) :
    ∀ i, depthBits I n i ≠ 0 → collision c i := by
  intro i hi
  exact h i (by by_contra hh; exact hi (supported_depth I n i hh))

theorem image_dimension (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (t a : 𝔹) : finrank 𝔹 (image I n c t a) = 4 := by
  rcases binary_cases t with rfl|rfl
  · rw [← add_zero a,image_unit hc h hn a 0]
    exact unit_dimension _ _
  · rw [image_ramified,ramified_dimension]

theorem image_lagrangian (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (t a : 𝔹) :
    (oddForm ε).orthogonal (image I n c t a) = image I n c t a := by
  rcases binary_cases t with rfl|rfl
  · rw [← add_zero a,image_unit hc h hn a 0]
    exact unit_lagrangian _ _ _
  · rw [image_ramified]
    exact ramified_lagrangian hc (active_depth h n) a

theorem image_intersection (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (t a : 𝔹) :
    image I n c t a ⊓ image I n c t (a+1) = if t = 0 then fixedUnits I else ⊥ := by
  rcases binary_cases t with rfl|rfl
  · have h₀ := image_unit hc h hn a 0
    rw [add_zero] at h₀
    rw [h₀,image_unit hc h hn a 1,ite_eq_left rfl,
      unit_intersection _ _ _ (admissible_splitting hc h a) (supported_depth _ _)]
  · rw [image_ramified,image_ramified,ramified_intersection,ite_eq_right one_ne_zero]

theorem classification (hc : reversed c ε) (h : ∀ i ∈ I, collision c i)
    (hn : ∀ i ∈ I, 0 < n i) (t a : 𝔹) :
    updateRank (image I n c t a) (image I n c t (a+1)) =
      if t = 0 then min I.card 2 else 4 := by
  rcases binary_cases t with rfl|rfl
  · have h₀ := image_unit hc h hn a 0
    rw [add_zero] at h₀
    rw [h₀,image_unit hc h hn a 1,ite_eq_left rfl]
    exact unit_rank _ _ _ (admissible_splitting hc h a) (supported_depth _ _)
  · rw [image_ramified,image_ramified,ramified_rank,ite_eq_right one_ne_zero]

end TwistCompatibility.Genus2.Local.Star
