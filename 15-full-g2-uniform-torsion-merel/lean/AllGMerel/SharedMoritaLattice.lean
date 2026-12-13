import Mathlib
import AllGMerel.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# The 10-Line Common Morita Multiplicity Lattice Proof on `X = A × (A / C)`

Completely formalizes Wave 13D §6.1 (eqs. `(16)–(19)`):
1. A sandwiched subquotient `J = (p^c T₂ + T₁) / T₁` inside `V / T₁` with
   `T ≤ T₁`, `p^c T₂ ≤ T'`, and cyclic `T' / T` is necessarily **cyclic**.
2. A cyclic additive group **cannot** surject onto the elementary abelian `p`-group
   `(𝔽_p)^m` for any prime `p` and `m ≥ 2`.
3. Consequently, whenever `n_D * d_0 ≥ 2` and `T₁, T₂` share the **same** Morita
   multiplicity lattice `N_w` on `X = A × (A/C)`, we must have `J = 0`, forcing
   `p^c T₂ ≤ T₁`, hence `p^{2c} T' ≤ T`, hence `v_p(n) ≤ 2 v_p(b)` for every prime `p`,
   and therefore **`n ∣ b^2`** (`eq. (19)`)!
-/

/-- Any cyclic additive group `G` has no surjective homomorphism onto
`(Fin m → ZMod p)` for a prime `p` and dimension `m ≥ 2`. -/
theorem not_surjective_isAddCyclic_to_fin_zmod {G : Type*} [AddCommGroup G]
    [IsAddCyclic G] {p m : ℕ} (hp : Nat.Prime p) (hm : 2 ≤ m)
    (φ : G →+ (Fin m → ZMod p)) : ¬ Function.Surjective φ := by
  intro hsurj
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := G)
  have : NeZero p := ⟨hp.ne_zero⟩
  let y : Fin m → ZMod p := φ g
  have hpy : p • y = 0 := by
    ext i
    simp [y]
  have hpz : (p : ℤ) • y = 0 := by
    rw [natCast_zsmul]
    exact hpy
  let f : Fin p → (Fin m → ZMod p) := fun r => (r : ℕ) • y
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨k, rfl⟩ := hg a
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hmod_nonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (ne_of_gt hp_pos)
    have hmod_lt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hp_pos
    let rNat : ℕ := (k % (p : ℤ)).toNat
    have hr_lt : rNat < p := by
      have : (rNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      omega
    refine ⟨⟨rNat, hr_lt⟩, ?_⟩
    change rNat • y = φ (k • g)
    rw [map_zsmul]
    change rNat • y = k • y
    have hdiv : (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) = k :=
      Int.mul_ediv_add_emod k (p : ℤ)
    have hkr : k • y = (k % (p : ℤ)) • y := by
      conv_lhs => rw [← hdiv]
      rw [add_zsmul, mul_comm (p : ℤ), mul_zsmul, hpz, zsmul_zero, zero_add]
    rw [hkr]
    have hcast : (rNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [← hcast, natCast_zsmul]
  have hcard : Fintype.card (Fin m → ZMod p) ≤ Fintype.card (Fin p) :=
    Fintype.card_le_of_surjective f hf
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card p, Fintype.card_fin] at hcard
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : p < p ^ m := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

/-- Subquotient cyclicity (Wave 13D §6.1): if `T ≤ T'`, `T ≤ T₁`, `p^c • T₂ ≤ T'`,
and `T' / T` is cyclic, then `J = (p^c • T₂ + T₁) / T₁` is cyclic. -/
theorem isAddCyclic_subquotient_of_sandwich {V : Type*} [AddCommGroup V]
    {T T' T₁ T₂ : AddSubgroup V} {p c : ℕ}
    (hT₁ : T ≤ T₁)
    (hT₂ : ∀ x ∈ T₂, (p ^ c) • x ∈ T')
    (hcyc : IsAddCyclic (T' ⧸ T.comap T'.subtype)) :
    IsAddCyclic (↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
      T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype) := by
  let S : AddSubgroup V := T₂.map (nsmulAddMonoidHom (p ^ c))
  have hS_le : S ≤ T' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hT₂ x hx
  let K : AddSubgroup T' := T.comap T'.subtype
  let H : AddSubgroup T' := S.comap T'.subtype
  let Hq : AddSubgroup (T' ⧸ K) := H.map (QuotientAddGroup.mk' K)
  have : IsAddCyclic (T' ⧸ K) := hcyc
  have : IsAddCyclic Hq := inferInstance
  obtain ⟨⟨g, hg_mem⟩, hg_gen⟩ := IsAddCyclic.exists_generator (α := Hq)
  rcases hg_mem with ⟨⟨s₀, hs₀'⟩, hs₀S, rfl⟩
  let J := ↥(S ⊔ T₁) ⧸ T₁.comap (S ⊔ T₁).subtype
  let g₀ : J := QuotientAddGroup.mk ⟨s₀, (le_sup_left : S ≤ S ⊔ T₁) hs₀S⟩
  refine ⟨g₀, ?_⟩
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H y =>
    rcases y with ⟨v, hv⟩
    rcases AddSubgroup.mem_sup.mp hv with ⟨s, hsS, t, htT₁, rfl⟩
    have hsT' : s ∈ T' := hS_le hsS
    have hmem : QuotientAddGroup.mk' K ⟨s, hsT'⟩ ∈ Hq :=
      ⟨⟨s, hsT'⟩, hsS, rfl⟩
    obtain ⟨k, hk⟩ := hg_gen ⟨QuotientAddGroup.mk' K ⟨s, hsT'⟩, hmem⟩
    have hk_val : k • QuotientAddGroup.mk' K ⟨s₀, hs₀'⟩ =
        QuotientAddGroup.mk' K ⟨s, hsT'⟩ := by
      exact congrArg Subtype.val hk
    have hdiff_K : k • (⟨s₀, hs₀'⟩ : T') - ⟨s, hsT'⟩ ∈ K := by
      have h1 : QuotientAddGroup.mk' K (k • (⟨s₀, hs₀'⟩ : T')) =
          QuotientAddGroup.mk' K ⟨s, hsT'⟩ := by
        rw [map_zsmul]
        exact hk_val
      have h2 := (QuotientAddGroup.eq).mp h1
      have h3 : -(k • (⟨s₀, hs₀'⟩ : T')) + ⟨s, hsT'⟩ ∈ K := h2
      have h4 := K.neg_mem h3
      simpa [sub_eq_add_neg, add_comm] using h4
    have hdiff_T : k • s₀ - s ∈ T := hdiff_K
    have hdiff_T₁ : k • s₀ - s ∈ T₁ := hT₁ hdiff_T
    refine ⟨k, ?_⟩
    change QuotientAddGroup.mk (k • (⟨s₀, (le_sup_left : S ≤ S ⊔ T₁) hs₀S⟩ : ↥(S ⊔ T₁))) =
      QuotientAddGroup.mk ⟨s + t, hv⟩
    rw [QuotientAddGroup.eq]
    change -(k • s₀) + (s + t) ∈ T₁
    have hrew : -(k • s₀) + (s + t) = -(k • s₀ - s) + t := by abel
    rw [hrew]
    exact T₁.add_mem (T₁.neg_mem hdiff_T₁) htT₁

/-- Decisive Common Morita Multiplicity Lattice step (Wave 13D §6.1 eqs. `(16)–(19)`):
when `n_D * d_0 ≥ 2` and the sandwiched lattices `T₁, T₂` share `N_w`, the subquotient
`J` MUST vanish (`p^c • T₂ ≤ T₁`), forcing `p^{2c} • T' ≤ T`. -/
theorem shared_morita_forced_inclusion {V : Type*} [AddCommGroup V]
    {T T' T₁ T₂ : AddSubgroup V} {p c m : ℕ}
    (hp : Nat.Prime p) (hm : 2 ≤ m)
    (hT₁ : T ≤ T₁)
    (hT₁_cap : ∀ x ∈ T₁, (p ^ c) • x ∈ T)
    (hT' : T' ≤ T₂)
    (hT₂_cap : ∀ x ∈ T₂, (p ^ c) • x ∈ T')
    (hcyc : IsAddCyclic (T' ⧸ T.comap T'.subtype))
    (hshared : ¬ (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) →
      ∃ f_w : ℕ, 1 ≤ f_w ∧
        ∃ φ : ↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
                T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype →+
              (Fin (m * f_w) → ZMod p),
          Function.Surjective φ) :
    (∀ x ∈ T₂, (p ^ c) • x ∈ T₁) ∧ (∀ x ∈ T', (p ^ (2 * c)) • x ∈ T) := by
  have hJ_zero : ∀ x ∈ T₂, (p ^ c) • x ∈ T₁ := by
    by_contra hne
    obtain ⟨f_w, hfw, φ, hsurj⟩ := hshared hne
    have : IsAddCyclic (↥(T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁) ⧸
        T₁.comap (T₂.map (nsmulAddMonoidHom (p ^ c)) ⊔ T₁).subtype) :=
      isAddCyclic_subquotient_of_sandwich hT₁ hT₂_cap hcyc
    have hdim2 : 2 ≤ m * f_w := by nlinarith only [hm, hfw]
    exact not_surjective_isAddCyclic_to_fin_zmod hp hdim2 φ hsurj
  refine ⟨hJ_zero, ?_⟩
  intro x hx
  have hx₂ : x ∈ T₂ := hT' hx
  have hpc : (p ^ c) • x ∈ T₁ := hJ_zero x hx₂
  have hp2c : (p ^ c) • ((p ^ c) • x) ∈ T := hT₁_cap _ hpc
  rw [← mul_nsmul', ← pow_add, ← two_mul] at hp2c
  exact hp2c

/-- Prime-power cyclic exponent extraction: if `T' / T` is cyclic of cardinality `p^e`
and annihilated by `p^{2c}`, then `e ≤ 2c`. -/
theorem cyclic_prime_pow_exp_le_two_c {V : Type*} [AddCommGroup V]
    {T T' : AddSubgroup V} {p c e : ℕ}
    (hp : Nat.Prime p)
    (hcyc : IsAddCyclic (T' ⧸ T.comap T'.subtype))
    (hcard : Nat.card (T' ⧸ T.comap T'.subtype) = p ^ e)
    (hkill : ∀ x ∈ T', (p ^ (2 * c)) • x ∈ T) :
    e ≤ 2 * c := by
  have hpos : 0 < Nat.card (T' ⧸ T.comap T'.subtype) := by
    rw [hcard]
    exact pow_pos hp.pos e
  have : Finite (T' ⧸ T.comap T'.subtype) := Nat.finite_of_card_ne_zero (ne_of_gt hpos)
  have : IsAddCyclic (T' ⧸ T.comap T'.subtype) := hcyc
  have : IsCyclic (Multiplicative (T' ⧸ T.comap T'.subtype)) := inferInstance
  obtain ⟨gM, hgM⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := Multiplicative (T' ⧸ T.comap T'.subtype))
  let g : T' ⧸ T.comap T'.subtype := Multiplicative.toAdd gM
  have hord : addOrderOf g = p ^ e := by
    have h1 : addOrderOf g = orderOf gM := rfl
    rw [h1, hgM, Nat.card_congr Multiplicative.toAdd]
    exact hcard
  have hgk : (p ^ (2 * c)) • g = 0 := by
    induction g using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk ((p ^ (2 * c)) • x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact hkill x.1 x.2
  have hdvd : p ^ e ∣ p ^ (2 * c) := by
    rw [← hord]
    exact addOrderOf_dvd_of_nsmul_eq_zero hgk
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd

/-- Full prime-by-prime divisibility (`eq. (19)`): for every `K`-simple abelian variety
`A` with `n_D * d_0 ≥ 2` and every `G_K`-stable finite cyclic subgroup `C`,
under Interfaces 4 & 5 we obtain `#C ∣ b(2g, d)^2`! -/
theorem shared_morita_cyclic_order_dvd_b_sq {α ιC : Type}
    {varDim baseDeg nD d0 : α → ℕ}
    {isKSimple : α → Prop}
    {validCyclic : α → ιC → Prop} {cyclicOrd : α → ιC → ℕ}
    {prodWithQuot : α → ιC → α}
    {orderControlled : α → ℕ → ℕ → Prop}
    (hM2 : NonCommutativeOrderControlInput varDim baseDeg orderControlled)
    (hMorita : MoritaExtensionLatticeDecompositionInput
      varDim baseDeg nD d0 isKSimple validCyclic cyclicOrd prodWithQuot orderControlled)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ A : α, varDim A = g → baseDeg A ≤ d → isKSimple A → 2 ≤ nD A * d0 A →
        ∀ C : ιC, validCyclic A C → cyclicOrd A C ∣ b ^ 2 := by
  obtain ⟨b, _, hb1, _, hctrl⟩ := hM2 (2 * g) d (by omega) hd
  refine ⟨b, hb1, ?_⟩
  intro A hdimA hdegA hsimp hnd2 C hC
  obtain ⟨hprodDim, hprodDeg, hord1, hloc⟩ := hMorita A C hsimp hC
  have hord_ne : cyclicOrd A C ≠ 0 := by omega
  have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  rw [← Nat.factorization_le_iff_dvd hord_ne hb2_ne]
  intro p
  by_cases hp : Nat.Prime p
  · have hc_ctrl : orderControlled (prodWithQuot A C) p (b.factorization p) :=
      hctrl (prodWithQuot A C) (by omega) (le_trans hprodDeg hdegA) p hp
    obtain ⟨V, hV, T, T', T₁, T₂, _hT, hT₁, hT₁_cap, hT', hT₂_cap, hcyc, hcard, hshared⟩ :=
      hloc p (b.factorization p) hp hc_ctrl
    have hinc := shared_morita_forced_inclusion hp hnd2 hT₁ hT₁_cap hT' hT₂_cap hcyc hshared
    have hexp := cyclic_prime_pow_exp_le_two_c hp hcyc hcard hinc.2
    rw [Nat.factorization_pow]
    simpa [Finsupp.smul_apply] using hexp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
