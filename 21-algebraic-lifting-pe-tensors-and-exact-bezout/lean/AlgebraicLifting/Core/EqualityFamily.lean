import AlgebraicLifting.Core.EqualityFrobenius

/-! Exact multiplicities on the fibers of the power map. Representatives
can depend on every coordinate of the label. -/

noncomputable section
namespace AlgebraicLifting.Core.Equality
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {h : ℕ}

def step (K : Type) [Fintype K] (h : ℕ) := (Fintype.card K - 1) / h

abbrev Tag (K : Type) [Field K] [Fintype K] (h : ℕ) :=
  ↥(powMonoidHom (step K h) : Kˣ →* Kˣ).range

def π (h : ℕ) : Kˣ →* Tag K h :=
  (powMonoidHom (step K h) : Kˣ →* Kˣ).rangeRestrict

theorem tag_card (hh : h ∣ Fintype.card K - 1) : Fintype.card (Tag K h) = h := by
  have hn := Fintype.one_lt_card (α := K)
  rw [← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_range Kˣ, Nat.card_units,
    Nat.card_eq_fintype_card, step, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hh),
    Nat.div_div_self hh (by omega)]

theorem tag_pow (hh : h ∣ Fintype.card K - 1) (z : Tag K h) : (z.val : K) ^ h = 1 := by
  obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp z.property
  rw [← hx]
  change ((x ^ step K h : Kˣ) : K) ^ h = 1
  rw [Units.val_pow_eq_pow_val, ← pow_mul, step, Nat.div_mul_cancel hh]
  exact FiniteField.pow_card_sub_one_eq_one _ x.ne_zero

variable {ι : Type}

def labels (h : ℕ) (x : ι → Kˣ) := π h ∘ x

theorem representatives (ι K : Type) [Field K] [Fintype K] (h : ℕ) :
    ∃ D : (ι → Tag K h) → ι → Kˣ, ∀ a, labels h (D a) = a := by
  have hs : Function.Surjective (π h : Kˣ → Tag K h) :=
    MonoidHom.rangeRestrict_surjective _
  choose f hf using hs
  exact ⟨fun a => f ∘ a, fun a => funext fun i => hf (a i)⟩

variable (F : Type) [Field F] [Fintype F] [Algebra F K] [Fintype ι] [DecidableEq ι]

def Admissible (B : Matrix ι ι K) (r : ι → K) (h : ℕ) : Prop :=
  ∀ (u : ι → F) i, affine F B r u i ≠ 0 ∧ affine F B r u i ^ step K h = 1

def zeros (B : Matrix ι ι K) (r : ι → K) (D : (ι → Tag K h) → ι → Kˣ) :=
  {x : ι → Kˣ // ∀ i, residual F B r (D (labels h x)) x i = 0}

instance (B : Matrix ι ι K) (r : ι → K) (D : (ι → Tag K h) → ι → Kˣ) :
    Fintype (zeros F B r D) :=
  inferInstanceAs (Fintype {x : ι → Kˣ // ∀ i, residual F B r (D (labels h x)) x i = 0})

def rootLabel (B : Matrix ι ι K) (r : ι → K) (D : (ι → Tag K h) → ι → Kˣ)
    (x : zeros F B r D) := labels h x.val

theorem fiber_size (B : Matrix ι ι K) (r : ι → K) (D : (ι → Tag K h) → ι → Kˣ)
    (hB : IsUnit B.det) (hD : ∀ a, labels h (D a) = a) (had : Admissible F B r h)
    (a : ι → Tag K h) :
    Fintype.card {x : zeros F B r D // rootLabel F B r D x = a} =
      Fintype.card F ^ Fintype.card ι := by
  let x (u : ι → F) (i : ι) : Kˣ := D a i * Units.mk0 (affine F B r u i) (had u i).1
  have label (u : ι → F) : labels h (x u) = a := by
    apply Eq.trans _ (hD a)
    funext i
    apply Subtype.ext
    apply Units.ext
    change ((x u i ^ step K h : Kˣ) : K) = ((D a i ^ step K h : Kˣ) : K)
    simp only [x, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, mul_pow,
      (had u i).2, mul_one]
  have sol (u : ι → F) : ∀ i, residual F B r (D (labels h (x u))) (x u) i = 0 := by
    rw [label, residual_iff, normalize_iff _ _ _ _ hB]
    exact ⟨u, funext fun i => mul_div_cancel_left₀ _ (D a i).ne_zero⟩
  let f : (ι → F) → {x : zeros F B r D // rootLabel F B r D x = a} :=
    fun u => ⟨⟨x u, sol u⟩, label u⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v e
      have he : x u = x v := congrArg (fun z => z.val.val) e
      apply affine_injective F B r hB
      funext i
      apply mul_left_cancel₀ (D a i).ne_zero
      exact congrArg (fun z : ι → Kˣ => (z i : K)) he
    · intro z
      have ht := z.val.property
      have hl : labels h z.val.val = a := z.property
      rw [hl, residual_iff, normalize_iff _ _ _ _ hB] at ht
      obtain ⟨u,hu⟩ := ht
      refine ⟨u, Subtype.ext (Subtype.ext (funext fun i => Units.ext ?_))⟩
      exact ((div_eq_iff (D a i).ne_zero |>.mp (congrFun hu i)).trans (mul_comm _ _)).symm
  rw [← Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_fun]

theorem total_size (B : Matrix ι ι K) (r : ι → K) (D : (ι → Tag K h) → ι → Kˣ)
    (hh : h ∣ Fintype.card K - 1) (hB : IsUnit B.det)
    (hD : ∀ a, labels h (D a) = a) (had : Admissible F B r h) :
    Fintype.card (zeros F B r D) = (h * Fintype.card F) ^ Fintype.card ι := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (rootLabel F B r D)), Fintype.card_sigma]
  simp only [fiber_size F B r D hB hD had, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    tag_card hh, smul_eq_mul, mul_pow]

end AlgebraicLifting.Core.Equality
