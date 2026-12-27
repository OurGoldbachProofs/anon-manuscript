import AlonTarsiAndRotaBasisSystems.AtrOrderBalance

/-!
# Simultaneous exchange and Rota arrangements

A presentation consists of a predicate on ordered bases. Its mixed lists must satisfy
the same predicate. Strong base orderability gives such a presentation for an arbitrary
matroid, with no representability or distinctness assumption between input bases.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order

variable {I J X : Type*}

/-- An exchange ordering for a system of ordered lists. -/
def Orderable (P : (I → X) → Prop) : Prop :=
  ∀ x y, P x → P y → ∃ e : Equiv.Perm I, ∀ s : Set I, P (mix x (y ∘ e) s)

/-- A square rearrangement of all entries by permutations within the input rows. -/
def Rota (P : (I → X) → Prop) (B : I → I → X) : Prop :=
  ∃ σ : I → Equiv.Perm I, ∀ j, P (fun i => B i (σ i j))

theorem mix_map (f : X → J) (x y : I → X) (s : Set I) :
    f ∘ mix x y s = mix (f ∘ x) (f ∘ y) s := by
  funext t
  by_cases h : t ∈ s
  · simp only [Function.comp_apply, mix_in _ _ h]
  · simp only [Function.comp_apply, mix_out _ _ h]

theorem mix_compl (x y : I → X) (s : Set I) :
    mix x y sᶜ = mix y x s := by
  funext t
  by_cases h : t ∈ s
  · rw [mix_in _ _ h, mix_out _ _ (show t ∉ sᶜ from fun h' => h' h)]
  · rw [mix_out _ _ h, mix_in _ _ (show t ∈ sᶜ from h)]

/-- The rectangular version allows arbitrary prepacking into admissible blocks. -/
theorem Orderable.repack [Fintype I] [Fintype J] {P : (I → X) → Prop}
    (hp : Orderable P) (hperm : ∀ x, P x → ∀ e : Equiv.Perm I, P (x ∘ e))
    (f : I × J → X) (w : J → I → I × J) (h : ∀ j, P (f ∘ w j))
    (hall : ∀ z, ∃ j t, w j t = z) :
    ∃ σ : I → Equiv.Perm J, ∀ j, P (fun i => f (i, σ i j)) := by
  let Q : J → (I → I × J) → Prop := fun _ x => P (f ∘ x)
  have hex : Exchange Q := by
    intro a b x y _ hx hy _ _
    obtain ⟨e, he⟩ := hp (f ∘ x) (f ∘ y) hx hy
    refine ⟨e, fun s => ?_⟩
    change P (f ∘ mix x (y ∘ e) s) ∧ P (f ∘ mix (y ∘ e) x s)
    rw [← mix_compl x (y ∘ e) s, mix_map, mix_map]
    exact ⟨he s, he sᶜ⟩
  exact balance hex (w := w) ⟨h, hall⟩ (fun _ x hx e => hperm (f ∘ x) hx e)

theorem Orderable.rota [Fintype I] {P : (I → X) → Prop}
    (hp : Orderable P) (hperm : ∀ x, P x → ∀ e : Equiv.Perm I, P (x ∘ e))
    (B : I → I → X) (hB : ∀ i, P (B i)) : Rota P B :=
  hp.repack hperm (fun z => B z.1 z.2) (fun j i => (j, i)) hB
    (fun z => ⟨z.1, z.2, rfl⟩)

/-- The set-level strong base-orderability condition. The complementary set gives
the simultaneous exchange in the reverse direction. -/
def StrongOrder (M : Matroid X) : Prop :=
  ∀ B C : Set X, M.IsBase B → M.IsBase C →
    ∃ e : B ≃ C, ∀ s : Set B,
      M.IsBase ((Subtype.val '' (sᶜ)) ∪ ((Subtype.val ∘ e) '' s))

/-- An enumerated basis, with no repeated entries. -/
def Base (M : Matroid X) (x : I → X) : Prop :=
  Function.Injective x ∧ M.IsBase (Set.range x)

theorem Base.permute {M : Matroid X} {x : I → X} (hx : Base M x) (e : Equiv.Perm I) :
    Base M (x ∘ e) :=
  ⟨hx.1.comp e.injective, by rw [e.surjective.range_comp]; exact hx.2⟩

theorem Base.of_range [Finite I] {M : Matroid X} {x y : I → X}
    (hx : Base M x) (hy : M.IsBase (Set.range y)) : Base M y := by
  refine ⟨Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq ?_), hy⟩
  rw [Set.image_univ, hy.ncard_eq_ncard_of_isBase hx.2, Set.ncard_range_of_injective hx.1,
    Set.ncard_univ]

theorem range_mix (x y : I → X) (s : Set I) :
    Set.range (mix x y s) = x '' sᶜ ∪ y '' s := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact Or.inr ⟨i, hi, (mix_in x y hi).symm⟩
    · exact Or.inl ⟨i, hi, (mix_out x y hi).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, mix_out x y hi⟩
    · exact ⟨i, mix_in x y hi⟩

theorem StrongOrder.orderable [Finite I] {M : Matroid X} (h : StrongOrder M) :
    Orderable (Base (I := I) M) := by
  intro x y hx hy
  obtain ⟨e, he⟩ := h (Set.range x) (Set.range y) hx.2 hy.2
  let a := Equiv.ofInjective x hx.1
  let b := Equiv.ofInjective y hy.1
  let f := (a.trans e).trans b.symm
  have hf : y ∘ f = (Subtype.val ∘ e) ∘ a := by
    funext i
    exact congrArg Subtype.val (b.apply_symm_apply (e (a i)))
  refine ⟨f, fun s => hx.of_range ?_⟩
  rw [range_mix, hf, Set.image_comp]
  have ha : x '' sᶜ = Subtype.val '' (a '' s)ᶜ := by
    rw [← a.image_compl, ← Set.image_comp]
    rfl
  rw [ha]
  exact he (a '' s)

/-- Rota's conjecture for all finite ranks of strongly base-orderable matroids. -/
theorem StrongOrder.rota [Fintype I] {M : Matroid X} (h : StrongOrder M)
    (B : I → I → X) (hB : ∀ i, Base M (B i)) : Rota (Base M) B :=
  h.orderable.rota (fun _ hx => hx.permute) B hB

/-- Direct input in the form of a family of sets, including intersecting bases. -/
theorem StrongOrder.arrange {n : ℕ} {M : Matroid X} (h : StrongOrder M)
    (B : Fin n → Set X) (hB : ∀ i, M.IsBase (B i))
    (hn : ∀ i, (B i).Finite ∧ (B i).ncard = n) :
    ∃ A : Fin n → Fin n → X, (∀ i, Function.Injective (A i) ∧ Set.range (A i) = B i) ∧
      ∀ j, Base M (fun i => A i j) := by
  classical
  let inst : ∀ i, Fintype (B i) := fun i => (hn i).1.fintype
  let e := fun i => Fintype.equivOfCardEq (α := Fin n) (β := B i) (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, (hn i).2])
  let x : Fin n → Fin n → X := fun i => Subtype.val ∘ e i
  have hr (i) : Set.range (x i) = B i := by
    rw [show x i = Subtype.val ∘ e i from rfl, (e i).surjective.range_comp]
    exact Subtype.range_coe
  have hx (i) : Base M (x i) :=
    ⟨Subtype.val_injective.comp (e i).injective, by rw [hr]; exact hB i⟩
  obtain ⟨σ, hσ⟩ := h.rota x hx
  refine ⟨fun i => x i ∘ σ i, fun i => ⟨((hx i).permute (σ i)).1, ?_⟩, hσ⟩
  rw [(σ i).surjective.range_comp, hr]

end Atr.Order
