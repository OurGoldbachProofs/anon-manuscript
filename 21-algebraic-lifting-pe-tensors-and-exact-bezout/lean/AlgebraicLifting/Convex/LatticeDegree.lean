import AlgebraicLifting.MixedVolume.Hilbert

/-! Vanishing of the top Hilbert difference in a coordinate hyperplane.
The extra label makes room for one more direction than the dimension. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

theorem flat_difference (P : ι → MixedVolume.Poly ι)
    (hz : mixedVolume (fun i => (P i).body) = 0) :
    ∃ a : ι →₀ ℕ, ∀ N : ℕ, diffAt (fun i => N • step i) univ
      (fun k => (latticeCount (cell P 0 k) : ℝ)) a = 0 := by
  let B : Set (ι → ℝ) := 0
  have hc : IsCompact B := isCompact_singleton
  have hb : B ⊆ Set.Ici 0 := Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)
  have hn : ∃ x : ι → ℕ, embed x ∈ B := ⟨0,by change embed (0 : ι → ℕ) = 0; ext; simp [embed]⟩
  obtain ⟨_,J,a,_,hj,hle,_,he⟩ := hilbert_difference (RingHom.id ℚ) one_ne_zero hc hb
    (fun _ : ι => 0) (P := P) (fun _ => Submodule.zero_mem _) univ
  obtain ⟨b,hm⟩ := dimension_increasing hc hb hj hle
  let u := ∑ i : ι, step i
  let d := fun n => dimension (space ℚ P B) J (n+u)
  let H := fun k => (latticeCount (cell P B k) : ℝ)
  have hd : ∀ n ≥ a+b, ∀ i, d n ≤ d (n + step i) := by
    intro n hn i
    unfold d
    rw [add_right_comm n (step i)]
    exact hm _ (le_add_self.trans (hn.trans le_self_add)) i
  have h0 (n) (h : a+b ≤ n) : diff univ H n = 0 := by
    rw [show diff univ H n = (d n : ℝ) from (he n (le_self_add.trans h)).symm]
    refine le_antisymm (le_trans ?_ hz.le) (Nat.cast_nonneg _)
    apply mv_of_diff P B hc hn n
    intro m hm'
    rw [← he m (le_self_add.trans (h.trans hm'))]
    exact Nat.cast_le.mpr (step_monotone _ d hd h hm')
  refine ⟨a+b, fun N => ?_⟩
  have h₁ := diff_telescope univ H (a+b) 0 (fun n hn' => (h0 n hn').ge) N
  have h₂ := diff_telescope univ (fun x => -H x) (a+b) 0 (by
    intro n hn'
    rw [diff, diffAt_neg, ← diff, h0 n hn', neg_zero]) N
  rw [mul_zero] at h₁
  rw [mul_zero,diffAt_neg,neg_nonneg] at h₂
  exact le_antisymm h₂ h₁

def pad {α : Type} [Zero α] (x : ι → α) : Option ι → α := fun j => j.elim 0 x

def padMap (ι : Type) : (ι → ℝ) →ₗ[ℝ] (Option ι → ℝ) where
  toFun := pad
  map_add' x y := by ext j; cases j <;> simp [pad]
  map_smul' t x := by ext j; cases j <;> simp [pad]

open scoped Classical in
def padded (P : MixedVolume.Poly ι) : MixedVolume.Poly (Option ι) := ⟨P.verts.image pad,P.ne.image pad⟩

theorem padded_body (P : MixedVolume.Poly ι) : (padded P).body = padMap ι '' P.body := by
  rw [MixedVolume.Poly.body,MixedVolume.Poly.body,hull,hull,LinearMap.image_convexHull,padded,coe_image,
    Set.image_image,Set.image_image]
  have e : (embed ∘ pad : (ι → ℕ) → Option ι → ℝ) = padMap ι ∘ embed := by
    ext x i
    cases i <;> simp [embed,padMap,pad]
  unfold Function.comp at e
  rw [e]

omit [Fintype ι] in
theorem lattice_pad (S : Set (ι → ℝ)) : latticeCount (padMap ι '' S) = latticeCount S := by
  let f : {x : ι → ℕ // embed x ∈ S} → {x : Option ι → ℕ // embed x ∈ padMap ι '' S} :=
    fun x => ⟨pad x.val,_,x.property,by ext j; cases j <;> simp [padMap,pad,embed]⟩
  symm
  refine Nat.card_eq_of_bijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (funext fun i => congrArg (fun a => a.val (some i)) h)
  rintro ⟨y,z,hz,he⟩
  have hy : embed (fun i => y (some i)) = z := funext fun i => (congrFun he (some i)).symm
  refine ⟨⟨fun i => y (some i),hy.symm ▸ hz⟩,Subtype.ext ?_⟩
  funext j
  cases j with
  | some i => rfl
  | none =>
    have h := congrFun he none
    change 0 = y none
    simp [embed,padMap,pad] at h
    exact_mod_cast h

omit [Fintype ι] in
theorem pad_smul (S : Set (ι → ℝ)) (t : ℝ) :
    padMap ι '' (t • S) = t • (padMap ι '' S) := by
  rw [← Set.image_smul,← Set.image_smul,Set.image_image,Set.image_image]
  simp only [map_smul]

theorem padded_mixed_zero (P : Option ι → MixedVolume.Poly ι) :
    mixedVolume (fun i => (padded (P i)).body) = 0 := by
  unfold mixedVolume
  apply sum_eq_zero
  intro s _
  simp_rw [padded_body]
  rw [← Set.image_finsetSum]
  have h : volume (padMap ι '' (∑ i ∈ s, (P i).body)) = 0 := by
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ : Option ι => (volume : Measure ℝ)) none 0)
    rintro _ ⟨y,_,rfl⟩
    rfl
  rw [Measure.real,h,ENNReal.toReal_zero,mul_zero]

end AlgebraicLifting.Convex
