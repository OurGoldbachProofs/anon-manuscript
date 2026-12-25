import CondensedAnalytic.LiquidTheory.NuclearCharge

/-! Composition of two Grothendieck nuclear expansions on real
normed spaces. Both end exponents may be one. -/
noncomputable section
open Filter Finset CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.Approx
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.ProductIdeal
variable {p q r a b : ℝ} {u v x y : ℕ → ℝ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}
  {φ : ℕ → E →L[ℝ] ℝ} {s : ℕ → F} {ψ : ℕ → F →L[ℝ] ℝ} {t : ℕ → G}

def merge {W : Type} (a b : ℕ → W) (i : ℕ) := Sum.elim a b (Equiv.natSumNatEquivNat.symm i)

theorem combine {T : E →L[ℝ] F} {φ' : ℕ → E →L[ℝ] ℝ} {s' : ℕ → F}
    (h : HasSum (Sum.elim (atoms φ s) (atoms φ' s')) T)
    (hp : Moment (size φ s) r) (hq : Moment (size φ' s') r) :
    HasSum (atoms (merge φ φ') (merge s s')) T ∧
      HasSum (fun i => size (merge φ φ') (merge s s') i ^ r)
        ((∑' i, size φ s i ^ r) + ∑' i, size φ' s' i ^ r) := by
  constructor
  · apply Equiv.natSumNatEquivNat.hasSum_iff.mp
    refine h.congr_fun ?_
    rintro (i|j) <;> simp [atoms,merge]
  · apply Equiv.natSumNatEquivNat.hasSum_iff.mp
    have hcost : HasSum (Sum.elim (fun i => size φ s i ^ r) (fun i => size φ' s' i ^ r))
        ((∑' i, size φ s i ^ r) + ∑' i, size φ' s' i ^ r) :=
      HasSum.sum (Summable.hasSum hp) (Summable.hasSum hq)
    refine hcost.congr_fun ?_
    rintro (i|j) <;> simp [size,merge]

variable [CompleteSpace F] [CompleteSpace G]

theorem compose (hf : HasSum (atoms φ s) A) (hg : HasSum (atoms ψ t) D)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r)
    (he : r⁻¹ = p⁻¹ + q⁻¹ - 1)
    (hs : Moment (size φ s) p) (ht : Moment (size ψ t) q) :
    ∃ (θ : ℕ → E →L[ℝ] ℝ) (z : ℕ → G), HasSum (atoms θ z) (D.comp A) ∧
      Moment (size θ z) r ∧ ∑' i, size θ z i ^ r ≤
        2 * (magnitude p (size φ s) * magnitude q (size ψ t))^r := by
  obtain ⟨x,hx⟩ := normalized hp (size_nn _ _) hs
  obtain ⟨y,hy⟩ := normalized hq (size_nn _ _) ht
  have hv := row_cost hp hq hq' hr he hx hy hg.summable
  have hw := column_cost hp hq hp' hr he hx hy hf.summable
  have h := partition (side x y) hf hg (sum_of_moment hp hp' (size_nn _ _) hs)
    (sum_of_moment hq hq' (size_nn _ _) ht)
  obtain ⟨hh,hk⟩ := combine h hv.1 hw.1
  refine ⟨_,_,hh,hk.summable,hk.tsum_eq.trans_le ?_⟩
  rw [two_mul]
  exact add_le_add hv.2 hw.2

def exponent (p q : ℝ) := (p⁻¹ + q⁻¹ - 1)⁻¹

lemma level (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) :
    0 < exponent p q ∧ exponent p q ≤ 1 := by
  have h : 1 ≤ p⁻¹ + q⁻¹ - 1 := by
    linarith [(one_le_inv₀ hp).mpr hp',(one_le_inv₀ hq).mpr hq']
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h),inv_le_one_of_one_le₀ h⟩

lemma strict (hp : 0 < p) (hpa : p < a) (ha : a ≤ 1)
    (hq : 0 < q) (hqb : q < b) (hb : b ≤ 1) : exponent p q < exponent a b := by
  have h := hp.trans hpa
  have k := hq.trans hqb
  unfold exponent
  apply (inv_lt_inv₀ _ _).mpr
  · linarith [(inv_lt_inv₀ h hp).mpr hpa,(inv_lt_inv₀ k hq).mpr hqb]
  · linarith [(one_le_inv₀ hp).mpr (hpa.le.trans ha),(one_le_inv₀ hq).mpr (hqb.le.trans hb)]
  · linarith [(one_le_inv₀ h).mpr ha,(one_le_inv₀ k).mpr hb]

theorem liquid (ha : a ≤ 1) (hb : b ≤ 1) (h : LiquidExpansion A a) (k : LiquidExpansion D b) :
    LiquidExpansion (D.comp A) (exponent a b) := by
  obtain ⟨φ,s,hf,p,hp,hpa,hs⟩ := h
  obtain ⟨ψ,t,hg,q,hq,hqb,ht⟩ := k
  have hu := hpa.le.trans ha
  have hv := hqb.le.trans hb
  have hr := (level hp hu hq hv).1
  obtain ⟨_,_,hm,hv',_⟩ := compose hf hg hp hu hq hv hr (inv_inv _) hs ht
  exact ⟨_,_,hm,_,hr,strict hp hpa ha hq hqb hb,hv'⟩

end CondensedAnalytic.LiquidTheory.ProductIdeal
