import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallFactor
import NoetherCalogeroMoserAndBrauerObstructions.NcmPrincipal
import NoetherCalogeroMoserAndBrauerObstructions.NcmDivisorKernel
import NoetherCalogeroMoserAndBrauerObstructions.NcmFWeightAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

abbrev WangPrime (L : Type*) [Field L] := PrimeLabel (MvPolynomial (Fin 8) L)

variable (L : Type*) [Field L]

theorem wang_divisor_realise (d : WangPrime L →₀ ℤ) :
    ∃ x : RationalField L 8, x ≠ 0 ∧ divisors x = d :=
  fractionDiv_realise (RationalField L 8) d

theorem wang_divisor_transport (ψ : RationalField L 8 →ₐ[L] RationalField L 8)
    {x y : RationalField L 8} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisors (ψ x) = divisors (ψ y) ↔ divisors x = divisors y := by
  have hn : ∀ {x}, ψ x ≠ 0 ↔ x ≠ 0 := map_ne_zero_iff ψ ψ.injective
  rw [divisors_eq_iff (hn.mpr hx) (hn.mpr hy), divisors_eq_iff hx hy]
  constructor
  · rintro ⟨a,ha⟩
    have hinj : Function.Injective ψ := ψ.injective
    exact ⟨a,hinj (by rw [map_mul,ψ.commutes,ha])⟩
  rintro ⟨a,ha⟩
  exact ⟨a,by rw [ha,map_mul,ψ.commutes]⟩

/-- A parametrization of the fixed field induces an injective map on
divisor lattices. All representatives of the same divisor differ by scalars. -/
theorem wang_divisor_embedding (ψ : RationalField L 8 →ₐ[L] RationalField L 8)
    (hψ : ∀ v, v ∈ Set.range ψ ↔ v ∈ regularField L 8)
    (σ : WangPrime L ≃ WangPrime L)
    (hsem : ∀ x : RationalField L 8, x ≠ 0 → (divisors x ∈ wangFixed σ ↔ Semi L x)) :
    ∃ j : (WangPrime L →₀ ℤ) →+ wangFixed σ, Function.Injective j ∧
      ∀ x : RationalField L 8, x ≠ 0 → (j (divisors x)).val = divisors (ψ x) := by
  let R (a : WangPrime L →₀ ℤ) (b : wangFixed σ) :=
    ∃ x : RationalField L 8, x ≠ 0 ∧ divisors x = a ∧ divisors (ψ x) = b.val
  have hn : ∀ {x}, ψ x ≠ 0 ↔ x ≠ 0 := map_ne_zero_iff ψ ψ.injective
  have hm (x : RationalField L 8) (hx : x ≠ 0) : divisors (ψ x) ∈ wangFixed σ :=
    (hsem _ (hn.mpr hx)).mpr (semi_fixed L (hn.mpr hx) ((hψ _).mp ⟨x,rfl⟩))
  have ht : ∀ a, ∃ b, R a b := by
    intro a
    obtain ⟨x,hx,rfl⟩ := wang_divisor_realise L a
    exact ⟨⟨_,hm x hx⟩,x,hx,rfl,rfl⟩
  have hf : ∀ a b b', R a b → R a b' → b = b' := by
    rintro a b b' ⟨x,hx,ha,hb⟩ ⟨y,hy,ha',hb'⟩
    exact Subtype.ext (hb.symm.trans (((wang_divisor_transport L ψ hx hy).mpr
      (ha.trans ha'.symm)).trans hb'))
  have ha : ∀ a b a' b', R a b → R a' b' → R (a+a') (b+b') := by
    rintro a b a' b' ⟨x,hx,rfl,hb⟩ ⟨y,hy,rfl,hb'⟩
    refine ⟨x*y,mul_ne_zero hx hy,divisors_mul hx hy,?_⟩
    rw [map_mul, divisors_mul (hn.mpr hx) (hn.mpr hy), hb, hb']
    rfl
  obtain ⟨j,hj⟩ := wang_graph_map R ht hf ha
  have he (x : RationalField L 8) (hx : x ≠ 0) :
      (j (divisors x)).val = divisors (ψ x) :=
    congrArg Subtype.val (hj _ ⟨_,hm x hx⟩ ⟨x,hx,rfl,rfl⟩)
  refine ⟨j,?_,he⟩
  intro a b e
  obtain ⟨x,hx,rfl⟩ := wang_divisor_realise L a
  obtain ⟨y,hy,rfl⟩ := wang_divisor_realise L b
  exact (wang_divisor_transport L ψ hx hy).mp
    ((he x hx).symm.trans ((congrArg Subtype.val e).trans (he y hy)))

variable [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

theorem wang_weight_congr {x y : RationalField L 8} (hx : Semi L x) (hy : Semi L y)
    (he : divisors x = divisors y) : weight L x = weight L y := by
  obtain ⟨a,ha⟩ := (divisors_eq_iff hx.1 hy.1).mp he
  have hn : a ≠ 0 := by
    intro e
    rw [e,map_zero,zero_mul] at ha
    exact hx.1 ha
  rw [ha, weight_scalar_mul L hn hy]

/-- The weight map on invariant divisors is independent of the chosen
rational function and surjects onto the cyclotomic character group. -/
theorem wang_divisor_quotient (σ : WangPrime L ≃ WangPrime L)
    (hsem : ∀ x : RationalField L 8, x ≠ 0 → (divisors x ∈ wangFixed σ ↔ Semi L x)) :
    ∃ q : wangFixed σ →+ ZMod 8, Function.Surjective q ∧
      ∀ (x : RationalField L 8) (d : wangFixed σ), Semi L x → divisors x = d.val →
        q d = weight L x := by
  let R (a : wangFixed σ) (b : ZMod 8) :=
    ∃ x : RationalField L 8, Semi L x ∧ divisors x = a.val ∧ weight L x = b
  have ht : ∀ a, ∃ b, R a b := by
    intro a
    obtain ⟨x,hx,e⟩ := wang_divisor_realise L a.val
    exact ⟨_,x,(hsem x hx).mp (e.symm ▸ a.property),e,rfl⟩
  have hf : ∀ a b b', R a b → R a b' → b = b' := by
    rintro a b b' ⟨x,hx,ha,rfl⟩ ⟨y,hy,ha',rfl⟩
    exact wang_weight_congr L hx hy (ha.trans ha'.symm)
  have ha : ∀ a b a' b', R a b → R a' b' → R (a+a') (b+b') := by
    rintro a b a' b' ⟨x,hx,he,rfl⟩ ⟨y,hy,he',rfl⟩
    refine ⟨x*y,semi_mul L hx hy,?_,weight_mul L hx hy⟩
    rw [divisors_mul hx.1 hy.1,he,he']
    rfl
  obtain ⟨q,hq⟩ := wang_graph_map R ht hf ha
  refine ⟨q,?_, fun x d hx he => hq _ _ ⟨x,hx,he,rfl⟩⟩
  intro i
  obtain ⟨x,hx,hi⟩ := weight_surjective L i
  exact ⟨⟨_,(hsem x hx.1).mpr hx⟩, hq _ _ ⟨x,hx,rfl,hi⟩⟩

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
