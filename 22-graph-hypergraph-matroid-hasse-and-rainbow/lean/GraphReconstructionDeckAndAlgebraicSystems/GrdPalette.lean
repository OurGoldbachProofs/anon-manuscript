import GraphReconstructionDeckAndAlgebraicSystems.GrdPartColor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I J : Type} (G : SimpleGraph V)

theorem paletteInvariant (p : I ≃ J) : ontoPaint G I = ontoPaint G J := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl V) p) ?_)
  intro c
  change _ ↔ GoodPaint G (p ∘ c) ∧ Function.Surjective (p ∘ c)
  constructor
  · exact fun h => ⟨fun a b e => p.injective.ne (h.1 a b e), p.surjective.comp h.2⟩
  · intro h
    refine ⟨fun a b e eq => h.1 a b e (congrArg p eq), fun i => ?_⟩
    obtain ⟨v, hv⟩ := h.2 (p i)
    exact ⟨v, p.injective hv⟩

variable [Fintype V] [DecidableEq I]

def usedPalette (c : {f : V → I // GoodPaint G f}) := Finset.univ.image c.val

def restrictPaint (S : Finset I)
    (c : {f // usedPalette G f = S}) (v : V) : S :=
  ⟨c.val.val v, (congrArg (fun T => c.val.val v ∈ T) c.property).mp
    (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩

theorem restrictValid (S : Finset I) (c : {f // usedPalette G f = S}) :
    GoodPaint G (restrictPaint G S c) ∧ Function.Surjective (restrictPaint G S c) := by
  refine ⟨fun a b h e => c.val.property a b h (congrArg Subtype.val e), fun i => ?_⟩
  have t : i.val ∈ usedPalette G c.val := c.property.symm ▸ i.property
  obtain ⟨v, _, e⟩ := Finset.mem_image.mp t
  exact ⟨v, Subtype.ext e⟩

theorem paletteCard (S : Finset I) : Nat.card {f // usedPalette G f = S} = ontoPaint G S := by
  let e : {f // usedPalette G f = S} → {c : V → S // GoodPaint G c ∧ Function.Surjective c} :=
    fun c => ⟨restrictPaint G S c, restrictValid G S c⟩
  refine Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (Subtype.ext (funext fun v => congrArg
      (fun c : {c : V → S // GoodPaint G c ∧ Function.Surjective c} => (c.val v).val) h))
  · intro c
    let f : {f : V → I // GoodPaint G f} :=
      ⟨fun x => (c.val x).val, fun a b h e => c.property.1 a b h (Subtype.ext e)⟩
    have he : usedPalette G f = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
        exact (c.val v).property
      · intro hi
        obtain ⟨v, hv⟩ := c.property.2 ⟨i, hi⟩
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, congrArg Subtype.val hv⟩
    exact ⟨⟨f, he⟩, rfl⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

theorem paintSum (G : SimpleGraph V) (r : ℕ) :
    Nat.card {c : V → Fin r // GoodPaint G c} =
      ∑ S : Finset (Fin r), ontoPaint G S := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (usedPalette G (I := Fin r))), Nat.card_sigma]
  exact Finset.sum_congr rfl fun S _ => paletteCard G S

theorem paintBound (G : SimpleGraph V) {I : Type} [Fintype I]
    (h : Fintype.card V < Fintype.card I) : ontoPaint G I = 0 := by
  classical
  have e : IsEmpty {c : V → I // GoodPaint G c ∧ Function.Surjective c} :=
    ⟨fun c => Nat.not_le_of_lt h (Fintype.card_le_of_surjective _ c.property.2)⟩
  unfold ontoPaint
  simp

theorem paintChoose (G : SimpleGraph V) (r : ℕ) :
    Nat.card {c : V → Fin r // GoodPaint G c} =
      ∑ k ∈ Finset.range (Fintype.card V + 1), r.choose k * ontoPaint G (Fin k) := by
  classical
  rw [paintSum]
  let S := (Finset.univ : Finset (Finset (Fin r))).filter (fun s => s.card ≤ Fintype.card V)
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro s _ hs
    have h : Fintype.card V < s.card := by simpa [S] using hs
    exact paintBound G (by rwa [Fintype.card_coe]))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card V + 1)) (fun i (hi : i ∈ S) =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))]
  apply Finset.sum_congr rfl
  intro k hk
  have e : S.filter (fun s => s.card = k) =
      (Finset.univ : Finset (Finset (Fin r))).filter (fun s => s.card = k) := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at *
    omega
  rw [e]
  have eq : ((Finset.univ : Finset (Finset (Fin r))).filter (fun s => s.card = k)).card =
      r.choose k := by
    rw [← Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]
  rw [← eq, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro s hs
  exact paletteInvariant G (Fintype.equivFinOfCardEq
    ((Fintype.card_coe s).trans (Finset.mem_filter.mp hs).2))

end GraphReconstructionDeckAndAlgebraicSystems
