import TwistCompatibility.Genus2.Local.StarForm

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

abbrev Pairs := Finset (Fin 3)

def supported (I : Pairs) : Submodule 𝔹 Bits where
  carrier := {x | ∀ i ∉ I, x i = 0}
  add_mem' := by
    intro x y h k i hi
    rw [Pi.add_apply,h i hi,k i hi,zero_add]
  zero_mem' := by intros i _; rfl
  smul_mem' := by
    intro a x h i hi
    rw [Pi.smul_apply,h i hi,smul_zero]

def restrictBits (I : Pairs) : supported I →ₗ[𝔹] (I → 𝔹) where
  toFun x i := x.val i.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem dim_supported (I : Pairs) : finrank 𝔹 (supported I) = I.card := by
  have h : Function.Bijective (restrictBits I) := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · exact congrFun hxy ⟨i,hi⟩
      · exact (x.property i hi).trans (y.property i hi).symm
    · intro y
      refine ⟨⟨fun i => if hi : i ∈ I then y ⟨i, hi⟩ else 0, ?_⟩, ?_⟩
      · intro i hi
        simp [hi]
      · funext i
        simp [restrictBits]
  rw [(LinearEquiv.ofBijective (restrictBits I) h).finrank_eq,finrank_pi]
  simp

def pairSpan (I : Pairs) := (supported I).map combine

theorem pair_mem {I : Pairs} {i : Fin 3} (hi : i ∈ I) : b i ∈ pairSpan I := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro j hj
    simp [show j ≠ i by exact fun e => hj (e.symm ▸ hi)]
  · simp [combine_apply,Pi.single_apply]

theorem perp_iff (I : Pairs) (u : V) :
    u ∈ weil.orthogonal (pairSpan I) ↔ ∀ i ∈ I, weil (b i) u = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · exact fun h _ hi => h _ (pair_mem hi)
  · rintro h _ ⟨x,hx,rfl⟩
    rw [combine_pairing]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ I
    · rw [h i hi,mul_zero]
    · rw [hx i hi,zero_mul]

theorem combine_isotropic (x y : Bits) : weil (combine x) (combine y) = 0 := by
  simp [combine_apply,map_sum,LinearMap.sum_apply,pair_orthogonal]

theorem pairSpan_isotropic (I : Pairs) : pairSpan I ≤ weil.orthogonal (pairSpan I) := by
  rintro _ ⟨x,_,rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  rintro _ ⟨y,_,rfl⟩
  exact combine_isotropic y x

theorem pairSpan_mono {I J : Pairs} (h : I ⊆ J) : pairSpan I ≤ pairSpan J := by
  apply Submodule.map_mono
  exact fun _ hx i hi => hx i (fun e => hi (h e))

theorem unique_coeffs {I : Pairs} (hc : I.card < 3) {x y : Bits}
    (hx : x ∈ supported I) (hy : y ∈ supported I) (he : combine x = combine y) : x = y := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show I.card < (Finset.univ : Pairs).card by simpa using hc)
  have hs := (combine_kernel (x-y)).mp (by rw [map_sub,he,sub_self])
  funext i
  have hz := (hs i).trans (hs k).symm
  simpa [hx k hk,hy k hk,sub_eq_zero] using hz

theorem dim_few {I : Pairs} (hc : I.card < 3) : finrank 𝔹 (pairSpan I) = I.card := by
  have hi : Function.Injective (combine.domRestrict (supported I)) :=
    fun x y h => Subtype.ext (unique_coeffs hc x.property y.property h)
  rw [pairSpan,← LinearMap.range_domRestrict,finrank_range_of_inj hi,dim_supported]

theorem dim_pairSpan (I : Pairs) : finrank 𝔹 (pairSpan I) = min I.card 2 := by
  by_cases hc : I.card < 3
  · rw [dim_few hc,min_eq_left (by omega)]
  have ht := Finset.card_le_univ I
  rw [Fintype.card_fin] at ht
  have he : I = Finset.univ := (Finset.card_eq_iff_eq_univ I).mp (by
    rw [Fintype.card_fin]; omega)
  have hl := Submodule.finrank_mono (pairSpan_mono
    (show ({0,1} : Pairs) ⊆ I by rw [he]; exact Finset.subset_univ _))
  rw [dim_few (by decide),show ({0,1} : Pairs).card = 2 by decide] at hl
  have hu := Submodule.finrank_mono (pairSpan_isotropic I)
  have hd := dimensionPerp weil_nondegenerate (pairSpan I)
  rw [dim_V] at hd
  omega

theorem empty_span : pairSpan ∅ = ⊥ := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq bot_le
  rw [finrank_bot,dim_pairSpan,Finset.card_empty,zero_min]

theorem N_vanishes {I : Pairs} {d : Bits} (hd : d ∈ supported I) {u : V}
    (hu : u ∈ weil.orthogonal (pairSpan I)) : N d u = 0 := by
  rw [N_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ I
  · rw [(perp_iff I u).mp hu i hi,mul_zero,zero_smul]
  · rw [hd i hi,zero_mul,zero_smul]

theorem disjoint_spans {I J : Pairs} (hd : Disjoint I J)
    (hc : (I ∪ J).card < 3 ∨ I = ∅ ∨ J = ∅) : Disjoint (pairSpan I) (pairSpan J) := by
  rcases hc with hc|rfl|rfl
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hx' : x ∈ supported (I ∪ J) := fun i hi => hx i (fun h => hi (Finset.mem_union_left _ h))
    have hy' : y ∈ supported (I ∪ J) := fun i hi => hy i (fun h => hi (Finset.mem_union_right _ h))
    have ey := unique_coeffs hc hy' hx' he
    have ex : x = 0 := by
      funext i
      by_cases hi : i ∈ I
      · exact (congrFun ey.symm i).trans (hy i (Finset.disjoint_left.mp hd hi))
      · exact hx i hi
    rw [ex,map_zero]
  · simp [empty_span]
  · simp [empty_span]

end TwistCompatibility.Genus2.Local.Star
