import AlgebraicLifting.MultiResV8.MinorWeight

/-! The selected equation separates every node, including after normalization by its split value. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical

variable {K : Type} [Field K]

def nodes (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) :=
  grid τ (fun k => labels (d (remaining i k)))

variable {i : Option ι}

theorem node_balance (p : nodes τ d i) :
    blockPowers (fun k => (p.val k).1) = blockPowers τ :=
  ((grid_mem _ _ _).mp p.property).2

theorem node_count (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) :
    Fintype.card (nodes τ d i) = intersection τ d i := by
  rw [Fintype.card_coe]
  exact grid_size τ (d ∘ remaining i)

def point (t : Params ι β K) (p : nodes τ d i) :=
  gridPoint τ t (remaining i) p.val

theorem point_unit (t : Params ι β K) (p : nodes τ d i) (j : β) :
    point t p (.inl j) = 1 := grid_unit t (remaining i) (node_balance p) j

theorem point_injective (t : Params ι β K) : Function.Injective (point (τ := τ) (d := d) (i := i) t) := by
  intro p q hpq
  apply Subtype.ext
  funext k
  have hp : eval (point t p) (factor τ t (remaining i k) (p.val k)) = 0 :=
    (factor_zero t (remaining i) (node_balance p) _ _).mpr ⟨k,rfl,rfl⟩
  rw [hpq] at hp
  obtain ⟨l,hl,he⟩ := (factor_zero t (remaining i) (node_balance q) _ _).mp hp
  rw [(remaining i).injective hl] at he
  exact he.symm

theorem point_value (t : Params ι β K) (p : nodes τ d i) (j : Option ι) :
    value (table τ d t) j (point t p) = 0 ↔ j ≠ i := by
  rw [← eval_form,form_table,splitForms,point,split_zero t (remaining i) (node_balance p)]
  constructor
  · rintro ⟨k,rfl,_⟩
    exact remaining_ne i _
  intro h
  obtain ⟨k,rfl⟩ := remaining_range i j h
  exact ⟨k,rfl,((grid_mem _ _ _).mp p.property).1 k⟩

theorem node_ne (t : Params ι β K) (p : nodes τ d i) :
    value (table τ d t) i (point t p) ≠ 0 := fun h => (point_value t p i).mp h rfl

def probeSlot (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι)
    (hd : ∀ k j, 0 < d k j) (u : ι) : Slot τ d i :=
  let d' := fun k j => d k j - (if τ u = j then 1 else 0)
  ⟨(initial τ d' i).val + Finsupp.single (.inr u) 1,fun j => by
    rw [map_add,(initial τ d' i).property,Finsupp.weight_single,one_smul]
    change d i j - (if τ u = j then 1 else 0) + (if τ u = j then 1 else 0) = _
    exact tsub_add_cancel_of_le (by split; exact hd i j; exact Nat.zero_le _)⟩

theorem probe_term (hd : ∀ k j, 0 < d k j) (u : ι) (x : β ⊕ ι → K)
    (hx : ∀ j, x (.inl j) = 1) : term i (probeSlot τ d i hd u) x = x (.inr u) := by
  let d' := fun k j => d k j - (if τ u = j then 1 else 0)
  have he := term_initial (τ := τ) (d := d') x hx i
  unfold term at he
  simp only [term,probeSlot,Finsupp.add_apply,pow_add,prod_mul_distrib]
  rw [he,one_mul,Fintype.prod_eq_single (.inr u)]
  · simp
  intro v hv
  simp [hv.symm]

def direction (t : Params ι β K) (p : nodes τ d i) (e : Slot τ d i) :=
  term i e (point t p) / value (table τ d t) i (point t p)

theorem dir_base (t : Params ι β K) (p : nodes τ d i) :
    direction t p (initial τ d i) = (value (table τ d t) i (point t p))⁻¹ := by
  rw [direction,term_initial _ (point_unit t p),one_div]

theorem dir_ne (t : Params ι β K) (p : nodes τ d i) : direction t p ≠ 0 := by
  intro h
  have he := congrFun h (initial τ d i)
  rw [dir_base] at he
  exact inv_ne_zero (node_ne t p) he

theorem dir_injective (hd : ∀ k j, 0 < d k j) (t : Params ι β K) :
    Function.Injective (direction (τ := τ) (d := d) (i := i) t) := by
  intro p q hp
  have he := congrFun hp (initial τ d i)
  rw [dir_base,dir_base,inv_inj] at he
  apply point_injective t
  funext v
  cases v with
  | inl j => rw [point_unit,point_unit]
  | inr u =>
    have hx := congrFun hp (probeSlot τ d i hd u)
    rw [direction,direction,he,probe_term hd _ _ (point_unit t p),
      probe_term hd _ _ (point_unit t q)] at hx
    exact (div_left_inj₀ (node_ne t q)).mp hx

theorem separate_nodes [Infinite K] (hd : ∀ k j, 0 < d k j) (t : Params ι β K) :
    ∃ b : Slot τ d i → K,
      Function.Injective (fun p : nodes τ d i => ∑ e, b e * direction t p e) ∧
      ∀ p : nodes τ d i, (∑ e, b e * direction t p e) ≠ 0 := by
  let f : Option (nodes τ d i) → Slot τ d i → K :=
    fun a => a.elim 0 (direction t)
  have hi : Function.Injective f := by
    rintro (_|p) (_|q) he
    · rfl
    · exact (dir_ne t q he.symm).elim
    · exact (dir_ne t p he).elim
    exact congrArg some (dir_injective hd t he)
  obtain ⟨b,hb⟩ := Bi.separate f hi
  refine ⟨b,fun p q h => Option.some.inj (hb (a₁ := some p) (a₂ := some q) h),?_⟩
  intro p hp
  exact Option.some_ne_none p (hb (by simpa [f] using hp))

end AlgebraicLifting.MultiResV8
