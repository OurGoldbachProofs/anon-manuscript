import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
namespace SelmerDescent
open Module Matrix LinearMap
-- Prefer the direct flatness instance of a field over itself.
attribute [local instance 2000] Module.Flat.self
variable {K : Type} [Field K] {n : ℕ}
abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Col (K : Type) (n : ℕ) := Fin n → K

def thin (B : Mat K n) : Prop :=
  ∀ y, B *ᵥ y ≠ 0 → ∃ f : Col K n →ₗ[K] K,
    ∀ x, dotProduct x (B *ᵥ y) = 0 → B *ᵥ x = f x • (B *ᵥ y)

def row (u : Col K n) : Col K n →ₗ[K] K where
  toFun x := dotProduct u x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

lemma outer (u v x : Col K n) :
    vecMulVec u v *ᵥ x = dotProduct v x • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, mul_assoc, mul_comm (∑ j, v j * x j) (u i)]

theorem singleton_thin (u : Col K n) : thin (vecMulVec u u) := by
  intro y h
  rw [outer] at h
  have hu : dotProduct u y ≠ 0 := by intro z; rw [z, zero_smul] at h; contradiction
  refine ⟨(dotProduct u y)⁻¹ • row u, fun x _ => ?_⟩
  rw [outer, outer, smul_smul]
  change _ = ((dotProduct u y)⁻¹ * dotProduct u x * dotProduct u y) • u
  rw [mul_right_comm, inv_mul_cancel₀ hu, one_mul]

lemma pair_thin_aux [CharP K 2] (u v y : Col K n) (hu : dotProduct u y ≠ 0) :
    ∃ f : Col K n →ₗ[K] K, ∀ x, dotProduct x ((vecMulVec u v + vecMulVec v u) *ᵥ y) = 0 →
      (vecMulVec u v + vecMulVec v u) *ᵥ x = f x • ((vecMulVec u v + vecMulVec v u) *ᵥ y) := by
  refine ⟨(dotProduct u y)⁻¹ • row u, ?_⟩
  intro x h
  simp only [add_mulVec, outer, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x u, dotProduct_comm x v] at h
  have e : dotProduct u y * dotProduct v x = dotProduct v y * dotProduct u x := by
    exact add_left_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)
  simp only [add_mulVec, outer, smul_add, smul_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ = ((dotProduct u y)⁻¹ * dotProduct u x * dotProduct v y) • u +
    ((dotProduct u y)⁻¹ * dotProduct u x * dotProduct u y) • v
  rw [mul_right_comm _ _ (dotProduct u y), inv_mul_cancel₀ hu, one_mul,
    mul_assoc, mul_comm (dotProduct u x), ← e, inv_mul_cancel_left₀ hu]

theorem pair_thin [CharP K 2] (u v : Col K n) :
    thin (vecMulVec u v + vecMulVec v u) := by
  intro y h
  by_cases e : dotProduct u y = 0
  · have f : dotProduct v y ≠ 0 := by
      intro f
      simp [add_mulVec, outer, e, f] at h
    rw [add_comm]
    exact pair_thin_aux v u y f
  exact pair_thin_aux u v y e

lemma by_kernel {A B : Mat K n} (h : ker A.mulVecLin ≤ ker B.mulVecLin) :
    B.rank ≤ A.rank := by
  have k := Submodule.finrank_mono h
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := B.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

lemma inject_kernel (A B : Mat K n) (hA : A.IsSymm) (hB : thin B) (t : K) (ht : t ≠ 1)
    (y : Col K n) (hy : (A+B) *ᵥ y = 0) (h : B *ᵥ y ≠ 0) :
    (A + t • B).rank ≤ A.rank := by
  obtain ⟨f,hf⟩ := hB y h
  have ay : A *ᵥ y = -(B *ᵥ y) := eq_neg_of_add_eq_zero_left (by rwa [← add_mulVec])
  have rel (x : Col K n) (hx : A *ᵥ x = 0) : B *ᵥ x = f x • (B *ᵥ y) := by
    apply hf
    have q : dotProduct x (A *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hx, zero_dotProduct]
    simpa [ay] using q
  let g : Col K n →ₗ[K] Col K n := (1-t) • LinearMap.id + t • f.smulRight y
  have form (x : Col K n) : g x = (1-t) • x + t • (f x • y) := rfl
  have hg (x : Col K n) (hx : A *ᵥ x = 0) : B *ᵥ g x = B *ᵥ x := by
    rw [form, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, ← rel x hx,
      ← add_smul, sub_add_cancel, one_smul]
  have hin : ∀ x ∈ ker A.mulVecLin, g x ∈ ker (A + t • B).mulVecLin := by
    intro x hx
    change A *ᵥ x = 0 at hx
    change (A + t • B) *ᵥ g x = 0
    rw [add_mulVec, smul_mulVec, hg x hx, form, mulVec_add, mulVec_smul, hx, smul_zero,
      zero_add, mulVec_smul, mulVec_smul, ay, rel x hx, smul_neg, smul_neg, neg_add_cancel]
  let j := g.restrict hin
  have inj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have e : g x.val = 0 := congrArg Subtype.val (mem_ker.mp hx)
    have a : A *ᵥ x.val = 0 := x.property
    have b : B *ᵥ x.val = 0 := by rw [← hg _ a, e, mulVec_zero]
    have c : f x.val = 0 := (smul_eq_zero.mp ((rel _ a).symm.trans b)).resolve_right h
    rw [form, c, zero_smul, smul_zero, add_zero] at e
    exact Subtype.ext ((smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ht.symm))
  have k := LinearMap.finrank_le_finrank_of_injective inj
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := (A+t • B).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left k _).trans (b.trans a.symm).le)

theorem one_block (A B : Mat K n) (hA : A.IsSymm) (hB : thin B) (t : K) :
    ∃ e : K, (e = 0 ∨ e = 1) ∧ (A + t • B).rank ≤ (A + e • B).rank := by
  by_cases ht : t = 1
  · exact ⟨1, Or.inr rfl, by rw [ht]⟩
  by_cases h : ∃ y, (A+B) *ᵥ y = 0 ∧ B *ᵥ y ≠ 0
  · obtain ⟨y, hy, hb⟩ := h
    exact ⟨0, Or.inl rfl, by simpa using inject_kernel A B hA hB t ht y hy hb⟩
  refine ⟨1, Or.inr rfl, ?_⟩
  rw [one_smul]
  apply by_kernel
  intro y hy
  change (A+B) *ᵥ y = 0 at hy
  have hb : B *ᵥ y = 0 := by by_contra hb; exact h ⟨y,hy,hb⟩
  rw [add_mulVec,hb,add_zero] at hy
  simp [mem_ker, hy, hb]

variable {ι : Type}
theorem binary (A : Mat K n) (B : ι → Mat K n) (hA : A.IsSymm)
    (hB : ∀ i, (B i).IsSymm ∧ thin (B i)) (I : Finset ι) (t : ι → K) :
    ∃ e : ι → K, (∀ i, e i = 0 ∨ e i = 1) ∧
      (A + ∑ i ∈ I, t i • B i).rank ≤ (A + ∑ i ∈ I, e i • B i).rank := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simp⟩
  | @insert i I hi ih =>
    have sym : (A + ∑ j ∈ I, t j • B j).IsSymm := by
      unfold Matrix.IsSymm
      rw [transpose_add, hA.eq, transpose_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, (hB j).1.eq]
    obtain ⟨b,hb,le⟩ := one_block _ _ sym (hB i).2 (t i)
    have sym' : (A + b • B i).IsSymm := by
      unfold Matrix.IsSymm
      rw [transpose_add, hA.eq, transpose_smul, (hB i).1.eq]
    obtain ⟨e,he,h⟩ := ih _ sym'
    refine ⟨Function.update e i b, fun j => ?_, ?_⟩
    · by_cases q : j = i
      · simpa [q] using hb
      simpa [q] using he j
    · have rest : ∑ j ∈ I, Function.update e i b j • B j = ∑ j ∈ I, e j • B j :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from fun f => hi (f ▸ hj))]
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Function.update_self, rest,
        ← add_assoc, ← add_assoc, add_right_comm A (t i • B i)]
      rw [add_right_comm A _ (b • B i)] at le
      exact le.trans h

#print axioms outer
#print axioms singleton_thin
#print axioms pair_thin_aux
#print axioms pair_thin
#print axioms by_kernel
#print axioms inject_kernel
#print axioms one_block
#print axioms binary
end SelmerDescent
