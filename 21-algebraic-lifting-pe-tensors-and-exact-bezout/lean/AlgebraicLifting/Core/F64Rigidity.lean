import AlgebraicLifting.Core.F64Polynomial

/-! Classification on the entire torus by nine labels. Each unperturbed
fiber is parametrized bijectively by two bits. A polynomial perturbation
in the first row removes exactly the identity label. -/

noncomputable section
namespace AlgebraicLifting.Core.F64
open scoped Classical

abbrev Point := Fin 2 → Kˣ

theorem torus_card : Fintype.card Point = 3969 := by
  rw [Fintype.card_fun, Fintype.card_units, card, Fintype.card_fin]
  decide

def label (x : Point) : Label :=
  ((label_exists _ (x 0).ne_zero).choose, (label_exists _ (x 1).ne_zero).choose)

theorem label_iff (x : Point) (j k : Fin 3) :
    label x = (j, k) ↔ (x 0 : K) ^ 21 = tag j ∧ (x 1 : K) ^ 21 = tag k := by
  have h := (label_exists _ (x 0).ne_zero).choose_spec
  have h' := (label_exists _ (x 1).ne_zero).choose_spec
  rw [h, h', tag_inj.eq_iff, tag_inj.eq_iff]
  exact Prod.ext_iff

def selector (i : Fin 2) : MvPolynomial (Fin 2) K :=
  ∑ j : Fin 3, MvPolynomial.X i ^ (21 * j.val)

def first (changed : Bool) : MvPolynomial (Fin 2) K :=
  poly 0 1 + if changed then MvPolynomial.C g * selector 0 * selector 1 else 0

def test (changed : Bool) (x : Point) : Prop :=
  MvPolynomial.eval (fun i => (x i : K)) (first changed) = 0 ∧
  MvPolynomial.eval (fun i => (x i : K)) (poly 1 0) = 0

theorem selector_eval (x : Point) (i : Fin 2) (j : Fin 3) (hj : (x i : K) ^ 21 = tag j) :
    MvPolynomial.eval (fun l => (x l : K)) (selector i) = if j = 0 then 1 else 0 := by
  simp only [selector, map_sum, map_pow, MvPolynomial.eval_X, pow_mul, hj]
  have h := geom_tag j 0
  simp only [show tag 0 = 1 by rfl, div_one, show (0 = j) = (j = 0) from propext eq_comm] at h
  exact h

theorem test_iff (changed : Bool) (x : Point) (j k : Fin 3) (hx : label x = (j, k)) :
    test changed x ↔
      eqn ((x 0 : K) / scale j k) ((x 1 : K) / scale k j) +
        (if changed ∧ (j, k) = (0, 0) then g else 0) = 0 ∧
      eqn ((x 1 : K) / scale k j) ((x 0 : K) / scale j k) = 0 := by
  obtain ⟨h₁, h₂⟩ := (label_iff x j k).mp hx
  have add : MvPolynomial.eval (fun l => (x l : K))
      (if changed then MvPolynomial.C g * selector 0 * selector 1 else 0) =
      (if changed ∧ (j, k) = (0, 0) then g else 0) := by
    cases changed
    · simp
    rw [ite_eq_left rfl, map_mul, map_mul, MvPolynomial.eval_C, selector_eval x 0 j h₁,
      selector_eval x 1 k h₂]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
  rw [test, first, map_add, add, poly_eval, poly_eval, row_eval _ _ j k h₁ h₂,
    row_eval _ _ k j h₂ h₁, mul_eq_zero, or_iff_right (scale_ne k j)]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.2
    simp [scale]
  · rw [add_zero, add_zero, mul_eq_zero, or_iff_right (scale_ne j k)]

def encode (j k : Fin 3) (u : Bool × Bool) : Point :=
  ![Units.mk0 (scale j k * coord u.1 u.2) (mul_ne_zero (scale_ne _ _) (coord_ne _ _)),
    Units.mk0 (scale k j * coord u.2 u.1) (mul_ne_zero (scale_ne _ _) (coord_ne _ _))]

theorem encode_label (j k : Fin 3) (u : Bool × Bool) : label (encode j k u) = (j, k) := by
  rw [label_iff]
  change (scale j k * coord u.1 u.2) ^ 21 = _ ∧ (scale k j * coord u.2 u.1) ^ 21 = _
  simp only [mul_pow, scale_tag, coord_pow, mul_one, and_self]

theorem bit_inj : Function.Injective bit := by
  intro i j h
  cases i <;> cases j <;> simp_all [bit]

theorem encode_inj (j k : Fin 3) : Function.Injective (encode j k) := by
  intro a b he
  have h₁ : scale j k * coord a.1 a.2 = scale j k * coord b.1 b.2 :=
    congrArg (fun x : Point => (x 0 : K)) he
  have h₂ : scale k j * coord a.2 a.1 = scale k j * coord b.2 b.1 :=
    congrArg (fun x : Point => (x 1 : K)) he
  have e₁ := mul_left_cancel₀ (scale_ne j k) h₁
  have e₂ := mul_left_cancel₀ (scale_ne k j) h₂
  apply Prod.ext <;> apply bit_inj
  · rw [← param_coord a.1 a.2, e₁, e₂, param_coord]
  · rw [← param_coord a.2 a.1, e₁, e₂, param_coord]

def Solutions (changed : Bool) := {x : Point // test changed x}

instance (changed : Bool) : Fintype (Solutions changed) :=
  inferInstanceAs (Fintype {x : Point // test changed x})

def fiber (changed : Bool) (a : Label) := {x : Solutions changed // label x.val = a}

instance (changed : Bool) (a : Label) : Fintype (fiber changed a) :=
  inferInstanceAs (Fintype {x : Solutions changed // label x.val = a})

theorem fiber_card (changed : Bool) (j k : Fin 3) :
    Fintype.card (fiber changed (j, k)) = if changed ∧ (j, k) = (0, 0) then 0 else 4 := by
  split
  · rename_i h
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun x => ?_⟩
    have e := (test_iff changed x.val.val j k x.property).mp x.val.property
    rw [ite_eq_left h] at e
    exact no_jump _ _ e.1 e.2
  rename_i h
  have htest (a : Bool × Bool) : test changed (encode j k a) := by
    rw [test_iff _ _ j k (encode_label j k a), ite_eq_right h, add_zero]
    change eqn (scale j k * coord a.1 a.2 / scale j k)
        (scale k j * coord a.2 a.1 / scale k j) = 0 ∧
      eqn (scale k j * coord a.2 a.1 / scale k j) (scale j k * coord a.1 a.2 / scale j k) = 0
    rw [mul_div_cancel_left₀ _ (scale_ne _ _), mul_div_cancel_left₀ _ (scale_ne _ _)]
    exact ⟨coord_eqn _ _, coord_eqn _ _⟩
  let f : Bool × Bool → fiber changed (j, k) := fun a =>
    ⟨⟨encode j k a, htest a⟩, encode_label _ _ _⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b e => encode_inj j k (congrArg (fun x => x.val.val) e), ?_⟩
    intro x
    have e := (test_iff changed x.val.val j k x.property).mp x.val.property
    rw [ite_eq_right h, add_zero] at e
    obtain ⟨u, v, hu, hv⟩ := solve _ _ e.1 e.2
    refine ⟨(u,v), Subtype.ext (Subtype.ext (funext fun i => Units.ext ?_))⟩
    fin_cases i
    · exact ((div_eq_iff (scale_ne j k) |>.mp hu).trans (mul_comm _ _)).symm
    · exact ((div_eq_iff (scale_ne k j) |>.mp hv).trans (mul_comm _ _)).symm
  rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
  simp

def load (changed : Bool) (a : ZMod 3 × ZMod 3) : ℕ :=
  Fintype.card (fiber changed ((ZMod.finEquiv 3).symm a.1, (ZMod.finEquiv 3).symm a.2))

theorem load_changed (a : ZMod 3 × ZMod 3) :
    load true a = if a = 0 then 0 else 4 := by
  rcases a with ⟨j, k⟩
  rw [load, fiber_card]
  simp [Prod.ext_iff]

theorem load_original (a : ZMod 3 × ZMod 3) : load false a = 4 := by
  simp [load, fiber_card]

theorem all_count (changed : Bool) :
    Fintype.card (Solutions changed) = if changed then 32 else 36 := by
  let f : Solutions changed → Label := fun x => label x.val
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  change (∑ a : Label, Fintype.card (fiber changed a)) = _
  rw [Fintype.sum_prod_type]
  simp only [fiber_card, Fin.sum_univ_three]
  cases changed <;> decide

theorem exact_count : Fintype.card (Solutions false) = 36 := all_count false

theorem deficit : Fintype.card (Solutions true) = 32 ∧
    36 - Fintype.card (Solutions true) = 4 := by rw [all_count]; decide

end AlgebraicLifting.Core.F64
