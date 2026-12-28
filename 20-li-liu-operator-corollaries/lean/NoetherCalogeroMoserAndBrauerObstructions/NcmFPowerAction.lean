import NoetherCalogeroMoserAndBrauerObstructions.NcmFPowerGalois

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField Polynomial

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

/-- The coordinate rule represents an actual automorphism of the rational
function field by a monomial substitution with entries in the m-th roots. -/
def acts (σ : ratField k n ≃ₐ[k] ratField k n) (π : Equiv.Perm (Fin n)) (c : Fin n → k) : Prop :=
  (∀ i, c i ^ m = 1) ∧ ∀ i, σ (rootVar k n i) = algebraMap k _ (c i) * rootVar k n (π i)

theorem powerRootImage {ζ : k} (hz : IsPrimitiveRoot ζ m)
    (σ : ratField k n ≃ₐ[k] ratField k n) (hσ : σ ∈ (powerBase k m n).fixingSubgroup)
    (i : Fin n) : ∃ j : Fin n, ∃ u : k, u ^ m = 1 ∧
      σ (rootVar k n i) = algebraMap k _ u * rootVar k n j := by
  let K := powerBase k m n
  obtain ⟨p,hp⟩ := descend_orbit k m n K le_rfl
  have he (x : ratField k n) : aeval x p = eval x (orbit k m n) := by
    rw [← hp, eval_map, aeval_def]
  let f := K.fixingSubgroupEquiv ⟨σ,hσ⟩
  have hx : aeval (rootVar k n i) p = 0 := by rw [he, orbit_eval]; exact ⟨i,rfl⟩
  have h := aeval_algHom_apply f (rootVar k n i) p
  rw [hx,map_zero,he,orbit_factor k m n hz] at h
  simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a.1, ζ ^ a.2.val, by rw [pow_right_comm, hz.pow_eq_one, one_pow], ha⟩

theorem powerRecognize {ζ : k} (hz : IsPrimitiveRoot ζ m)
    (σ : ratField k n ≃ₐ[k] ratField k n) (hσ : σ ∈ (powerBase k m n).fixingSubgroup) :
    ∃ π c, acts k m n σ π c := by
  choose f c hc hf using powerRootImage k m n hz σ hσ
  have h (i : Fin n) : σ (powerVar k m n i) = powerVar k m n (f i) := by
    rw [powerVar, _root_.map_pow, hf, mul_pow, ← _root_.map_pow, hc, map_one,
      one_mul, powerVar]
  have hi : Function.Injective f := by
    intro i j hij
    apply (powerIndependent k m n).injective
    apply σ.injective
    rw [h, h, hij]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), c, hc, hf⟩

theorem powerEquivariance {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (h : acts k m n σ π c) (x : ratField k n) :
    σ (powerMap k m n x) = powerMap k m n (permAction k n π x) := by
  have he : σ.toAlgHom.comp (powerMap k m n) =
      (powerMap k m n).comp (permAction k n π).toAlgHom := by
    apply Signed.rootExt
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, powerMap_root,
      permAction_rootVar, powerVar, _root_.map_pow, h.2, mul_pow]
    rw [← _root_.map_pow, h.1, map_one, one_mul]
  exact AlgHom.congr_fun he x

theorem acts_base {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (h : acts k m n σ π c) : σ ∈ (powerBase k m n).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x,hx,rfl⟩
  change σ (powerMap k m n x) = powerMap k m n x
  rw [powerEquivariance k m n h, (mem_symField k n _).mp hx π]

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
