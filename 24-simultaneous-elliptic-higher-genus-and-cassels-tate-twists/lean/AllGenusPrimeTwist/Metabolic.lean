import AllGenusPrimeTwist.SingleFlip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Neighbouring maximal singular spaces. The old space is self-orthogonal
for the split polar pairing with coordinate functionals dual to the second factor. -/
namespace AllGenusPrimeTwist.Metabolic
open LinearMap Module
abbrev F := ZMod 2
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]

theorem rank_loss (f : E →ₗ[F] F) (h : f ≠ 0) :
    finrank F (ker f) + 1 = finrank F E := by
  have s := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (surjective_iff_ne_zero.mpr h),finrank_top,finrank_self] at s
  omega

theorem axes (f h : E →ₗ[F] F) (q : ∀ x, f x * h x = 0)
    (hit : f ≠ 0 ∨ h ≠ 0) :
    finrank F (ker f) + 1 = finrank F (ker h) ∨
    finrank F (ker h) + 1 = finrank F (ker f) := by
  by_cases hf : f = 0
  · right
    rw [hf,LinearMap.ker_zero,finrank_top]
    exact rank_loss h (hit.resolve_left (not_ne_iff.mpr hf))
  obtain ⟨x,hx⟩ := (surjective_iff_ne_zero.mpr hf) 1
  have hx' : h x = 0 := by simpa [hx] using q x
  have hh : h = 0 := by
    ext y
    have hy := q (x+y)
    rw [map_add,map_add,hx,hx',zero_add,add_mul,q y,add_zero,one_mul] at hy
    exact hy
  left
  rw [hh,LinearMap.ker_zero,finrank_top]
  exact rank_loss f hf

variable (V : E →ₗ[F] (ι → F)) (i : ι)

def exceptAt : Submodule F E where
  carrier := {x | ∀ j, j ≠ i → V x j = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb j hj => by simp [ha j hj,hb j hj]
  smul_mem' := fun c a ha j hj => by simp [ha j hj]

def lastRow (f : E →ₗ[F] F) : exceptAt V i →ₗ[F] F :=
  f.comp (exceptAt V i).subtype

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional F E] in
theorem codim (W : E →ₗ[F] (ι → F)) (f : E →ₗ[F] F)
    (test : ∀ a, W a = 0 ↔ a ∈ exceptAt V i ∧ f a = 0) :
    finrank F (ker W) = finrank F (ker (lastRow V i f)) := by
  rw [← Submodule.finrank_map_subtype_eq (exceptAt V i)]
  suffices ker W = Submodule.map (exceptAt V i).subtype (ker (lastRow V i f)) by rw [this]
  ext a
  rw [mem_ker,test]
  exact ⟨fun ⟨ha,hz⟩ => ⟨⟨a,ha⟩,hz,rfl⟩, fun ⟨u,hu,eq⟩ => eq ▸ ⟨u.property,hu⟩⟩

/-- In a hyperbolic basis U,V, impose V=0, then exchange just one coordinate.
The maximality assumption is the annihilator condition on horizontal vectors. -/
theorem neighbour (U W : E →ₗ[F] (ι → F))
    (quad : ∀ a, ∑ j, V a j * U a j = 0)
    (maximal : ∀ f : (ι → F) →ₗ[F] F, (∀ a, f (V a) = 0) →
      ∃ a, V a = 0 ∧ ∀ j, U a j = f (Pi.single j 1))
    (sw : ∀ a, W a = 0 ↔ a ∈ exceptAt V i ∧ U a i = 0) :
    finrank F (ker V) + 1 = finrank F (ker W) ∨
    finrank F (ker W) + 1 = finrank F (ker V) := by
  let u := (LinearMap.proj i).comp U
  let v := (LinearMap.proj i).comp V
  have test (a : E) : V a = 0 ↔ a ∈ exceptAt V i ∧ v a = 0 := by
    constructor
    · intro ha
      exact ⟨fun j _ => congrFun ha j,congrFun ha i⟩
    rintro ⟨ha,h⟩
    ext j
    by_cases hj : j = i
    · subst j; exact h
    exact ha j hj
  rw [codim V i V v test,codim V i W u sw]
  apply axes
  · intro x
    have h := quad x.val
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [x.property j hj,zero_mul])
      (by simp)] at h
    exact h
  by_cases he : Pi.single i (1 : F) ∈ LinearMap.range V
  · left
    obtain ⟨x,hx⟩ := he
    let y : exceptAt V i := ⟨x,fun j hj => by rw [hx, Pi.single_eq_of_ne hj]⟩
    intro eq
    have h : V x i = 0 := DFunLike.congr_fun eq y
    simp [hx] at h
  right
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem he
  obtain ⟨x,hx,ex⟩ := maximal f (fun a => hk ⟨a,rfl⟩)
  intro eq
  have h : U x i = 0 := DFunLike.congr_fun eq ⟨x,((test x).mp hx).1⟩
  exact hf ((ex i).symm.trans h)

theorem path (s : ℕ → ℕ) (r : ℕ)
    (step : ∀ i < r, s i+1 = s (i+1) ∨ s (i+1)+1 = s i) :
    s r ≤ s 0 + r ∧ s 0 ≤ s r + r ∧ (s r + s 0) % 2 = r % 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    have := ih (fun i hi => step i (by omega))
    rcases step r (by omega) with h | h <;> omega

end AllGenusPrimeTwist.Metabolic
