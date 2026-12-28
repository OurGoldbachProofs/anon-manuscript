import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallDivisorMaps
import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

/-- A weight-zero eigenfunction belongs to the image of the putative
rational parametrization, which identifies the kernel exactly. -/
theorem wang_divisor_exact
    (ψ : RationalField L 8 →ₐ[L] RationalField L 8)
    (hψ : ∀ v, v ∈ Set.range ψ ↔ v ∈ regularField L 8)
    (σ : WangPrime L ≃ WangPrime L)
    (hsem : ∀ x : RationalField L 8, x ≠ 0 → (divisors x ∈ wangFixed σ ↔ Semi L x))
    (j : (WangPrime L →₀ ℤ) →+ wangFixed σ) (q : wangFixed σ →+ ZMod 8)
    (hj : ∀ x : RationalField L 8, x ≠ 0 → (j (divisors x)).val = divisors (ψ x))
    (hq : ∀ (x : RationalField L 8) (d : wangFixed σ), Semi L x → divisors x = d.val →
      q d = weight L x)
    (d : wangFixed σ) : q d = 0 ↔ ∃ a, j a = d := by
  constructor
  · intro he
    obtain ⟨x,hx,hd⟩ := wang_divisor_realise L d.val
    have hs := (hsem x hx).mp (hd.symm ▸ d.property)
    have hw : weight L x = 0 := (hq x d hs hd).symm.trans he
    obtain ⟨y,hy⟩ := (hψ x).mpr ((weight_zero_iff L hs).mp hw)
    have hn : y ≠ 0 := fun h => hx (by rw [← hy,h,map_zero])
    exact ⟨divisors y, Subtype.ext ((hj y hn).trans (by rw [hy,hd]))⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx,rfl⟩ := wang_divisor_realise L a
    have hm := (hψ (ψ x)).mp ⟨x,rfl⟩
    have hs := semi_fixed L ((map_ne_zero_iff ψ ψ.injective).mpr hx) hm
    exact (hq (ψ x) _ hs (hj x hx).symm).trans ((weight_zero_iff L hs).mpr hm)

variable [MulAction (ZMod 8)ˣ (WangPrime L)]

/-- A rational parametrization over the ground field extends to a
coefficient-equivariant parametrization, incompatible with the weight sequence. -/
theorem wang_divisor_obstruction
    (ψ : RationalField L 8 →ₐ[L] RationalField L 8)
    (hψ : ∀ v, v ∈ Set.range ψ ↔ v ∈ regularField L 8)
    (hτ : ∀ τ u, coeffAct L τ (ψ u) = ψ (coeffAct L τ u))
    (σ : WangPrime L ≃ WangPrime L)
    (hs : ∀ (g : (ZMod 8)ˣ) i, σ (g • i) = g • σ i)
    (hdiv : ∀ (g : (ZMod 8)ˣ) (x : RationalField L 8), x ≠ 0 →
      divisors (coeffAct L (γ L g) x) = g • divisors x)
    (hsem : ∀ x : RationalField L 8, x ≠ 0 → (divisors x ∈ wangFixed σ ↔ Semi L x)) :
    False := by
  obtain ⟨j,hji,hj⟩ := wang_divisor_embedding L ψ hψ σ hsem
  obtain ⟨q,hqs,hq⟩ := wang_divisor_quotient L σ hsem
  refine wang_permutation_obstruction σ hs j q hji hqs
    (wang_divisor_exact L ψ hψ σ hsem j q hj hq) ?_ ?_
  · intro g a
    obtain ⟨x,hx,rfl⟩ := wang_divisor_realise L a
    have ht := (map_ne_zero_iff _ (coeffAct L (γ L g)).injective).mpr hx
    rw [← hdiv g x hx,hj _ ht,hj x hx,← hτ,hdiv g _ ((map_ne_zero_iff ψ ψ.injective).mpr hx)]
  · intro g a b e
    obtain ⟨x,hx,hd⟩ := wang_divisor_realise L a.val
    have ht := (hsem x hx).mp (hd.symm ▸ a.property)
    have hv : divisors (coeffAct L (γ L g) x) = b.val := by rw [hdiv g x hx,hd,e]
    rw [hq x a ht hd,hq _ b (semi_action L g ht) hv,weight_action L g ht]

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
