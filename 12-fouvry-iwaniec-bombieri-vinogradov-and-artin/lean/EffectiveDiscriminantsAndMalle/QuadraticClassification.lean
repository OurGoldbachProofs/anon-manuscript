import Mathlib
import EffectiveDiscriminantsAndMalle.ReducedForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.QuadraticClassification

/-- A reduced integral form with middle coefficient of magnitude b.
Index i = 0 means +b, i = 1 means -b. -/
def Reduced (d a b c i : ℕ) : Prop :=
  0 < a ∧ b ≤ a ∧ a ≤ c ∧ 4*a*c = d+b*b ∧ (i = 0 ∨ i = 1 ∧ 0 < b ∧ b < a ∧ a < c)

def Forms (d : ℕ) := {x : ℕ × ℕ × ℕ × ℕ // Reduced d x.1 x.2.1 x.2.2.1 x.2.2.2}

def positions (d : ℕ) := Σ j : Fin d, Σ b : Fin (j.val+2), Fin (ReducedForms.signs d (j.val+1) b)

theorem fundamental_iff (d : ℕ) :
    ReducedForms.fundamental d ↔
      (d % 4 = 3 ∨ d % 16 = 4 ∨ d % 16 = 8) ∧ Squarefree (ReducedForms.base d) := by
  unfold ReducedForms.fundamental
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨h, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
    intro x hx
    exact fun hdiv => hs x hx.two_le (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  · rintro ⟨h,hs⟩
    refine ⟨h, ?_⟩
    intro x hx e
    have hunit := Nat.isUnit_iff.mp (hs x (Nat.dvd_iff_mod_eq_zero.mpr e))
    omega

theorem first_bound {d a b c i : ℕ} (h : Reduced d a b c i) : 3*a*a ≤ d := by
  obtain ⟨_,hb,hc,he,_⟩ := h
  nlinarith only [he, Nat.mul_self_le_mul_self hb, Nat.mul_le_mul_left (4*a) hc]

theorem position_iff (d a b i : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    i < ReducedForms.signs d a b ↔
      Reduced d a b ((d+b*b)/(4*a)) i := by
  let n := d+b*b
  let c := n/(4*a)
  have h4 : 0 < 4*a := by omega
  have hd : n % (4*a) = 0 ↔ 4*a*c = n :=
    ⟨fun e => Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr e),
      fun e => Nat.dvd_iff_mod_eq_zero.mp ⟨c,e.symm⟩⟩
  by_cases e : 4*a*c = n
  · have hle : 4*a*a ≤ n ↔ a ≤ c := by
      rw [← e]
      exact ⟨fun h => Nat.le_of_mul_le_mul_left h h4, Nat.mul_le_mul_left _⟩
    have hlt : 4*a*a < n ↔ a < c := by
      rw [← e]
      exact mul_lt_mul_iff_right₀ h4
    unfold ReducedForms.signs Reduced
    change i < (if n % (4*a) == 0 && 4*a*a ≤ n then
      if 0 < b && b < a && 4*a*a < n then 2 else 1 else 0) ↔
       0 < a ∧ b ≤ a ∧ a ≤ c ∧ 4*a*c = n ∧ (i = 0 ∨ i = 1 ∧ 0 < b ∧ b < a ∧ a < c)
    simp [ha,hb,e,hd.mpr e,hle,hlt]
    split_ifs <;> omega
  · have hn : (d+b*b) % (4*a) ≠ 0 := mt hd.mp e
    change i < ReducedForms.signs d a b ↔ Reduced d a b c i
    simp [ReducedForms.signs, Reduced, hn, show 4*a*c ≠ d+b*b from e]

def toForm (d : ℕ) (x : positions d) : Forms d :=
  ⟨(x.1.val+1, x.2.1.val, (d+x.2.1.val*x.2.1.val)/(4*(x.1.val+1)), x.2.2.val),
    (position_iff d _ _ _ (Nat.succ_pos _) (Nat.le_of_lt_succ x.2.1.isLt)).mp x.2.2.isLt⟩

theorem row_sum (d a b : ℕ) :
    ReducedForms.row d a b = ∑ j : Fin (b+1), ReducedForms.signs d a j := by
  induction b with
  | zero => simp [ReducedForms.row]
  | succ b ih =>
    rw [ReducedForms.row, ih, Fin.sum_univ_castSucc (n := b+1)]
    rfl

theorem row_vanishes (d a : ℕ) (hd : d < 3*a*a) : ReducedForms.row d a a = 0 := by
  rw [row_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_contra h
  have hj := Nat.le_of_lt_succ j.isLt
  have hi : 0 < ReducedForms.signs d a j := Nat.pos_of_ne_zero h
  have ha : 0 < a := by
    by_contra hz
    simp [Nat.eq_zero_of_not_pos hz] at hd
  exact Nat.not_le.mpr hd (first_bound ((position_iff d _ _ _ ha hj).mp hi))

theorem rows_sum (d a n : ℕ) :
    ReducedForms.rows d a n = ∑ j : Fin n, ReducedForms.row d (j.val+a) (j.val+a) := by
  induction n generalizing a with
  | zero => simp [ReducedForms.rows]
  | succ n ih =>
    by_cases h : 3*a*a ≤ d
    · rw [ReducedForms.rows, ite_eq_left h, ih, Fin.sum_univ_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [ReducedForms.rows, ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro j _
      exact row_vanishes _ _ (lt_of_lt_of_le (Nat.lt_of_not_ge h)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_add_left a j.val))
          (Nat.le_add_left a j.val)))

theorem card_positions (d : ℕ) : Nat.card (positions d) = ReducedForms.count d := by
  unfold positions ReducedForms.count
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, rows_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_sigma, row_sum]
  simp

theorem square_mod_four (b : ℕ) : b*b % 4 = 0 ∨ b*b % 4 = 1 := by
  have h : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases h with h|h|h|h <;> simp [h]

theorem primitive {d a b c i p : ℕ} (hf : ReducedForms.fundamental d)
    (h : Reduced d a b c i) (hp : p.Prime) (ha : p ∣ a) (hb : p ∣ b) (hc : p ∣ c) : False := by
  have eqn := h.2.2.2.1
  have hsq : p*p ∣ d := by
    apply (Nat.dvd_add_iff_left (Nat.mul_dvd_mul hb hb)).mpr
    rw [← eqn]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right ha 4) hc
  have e := hf.2 p hp.two_le
  apply e
  rw [← Nat.dvd_iff_mod_eq_zero]
  unfold ReducedForms.base
  split
  · exact hsq
  next he =>
    have hm := hf.1
    by_cases hp2 : p = 2
    · subst p
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      obtain ⟨z,hz⟩ := hc
      have aux : 16 * (x*z) = d + 4*(y*y) := by
        rw [hx,hy,hz] at eqn
        nlinarith only [eqn]
      have := square_mod_four y
      omega
    have h2 := hp.coprime_iff_not_dvd.mpr
      (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
    have h4 : (p*p).Coprime 4 := (h2.mul_left h2).mul_right (h2.mul_left h2)
    apply h4.dvd_of_dvd_mul_left
    rwa [show 4*(d/4) = d by omega]

def toPosition (d : ℕ) (x : Forms d) : positions d := by
  rcases x with ⟨⟨a,b,c,i⟩, h⟩
  change Reduced d a b c i at h
  cases a with
  | zero => exact (Nat.not_lt_zero 0 h.1).elim
  | succ j =>
    have hj : j < d := by
      have := first_bound h
      nlinarith
    have he : (d+b*b)/(4*(j+1)) = c :=
      Nat.div_eq_of_eq_mul_right (by omega) h.2.2.2.1.symm
    refine ⟨⟨j,hj⟩,⟨b,Nat.lt_succ_of_le h.2.1⟩,⟨i,?_⟩⟩
    apply (position_iff d _ _ _ h.1 h.2.1).mpr
    rwa [he]

def gaussEncoding (d : ℕ) : positions d ≃ Forms d where
  toFun := toForm d
  invFun := toPosition d
  left_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨i, hi⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨a,b,c,i⟩, h⟩
    change Reduced d a b c i at h
    cases a with
    | zero => exact (Nat.not_lt_zero 0 h.1).elim
    | succ j =>
      apply Subtype.ext
      change (j+1, b, (d+b*b)/(4*(j+1)), i) = (j+1, b, c, i)
      rw [Nat.div_eq_of_eq_mul_right (by omega : 0 < 4*(j+1)) h.2.2.2.1.symm]

theorem card_forms (d : ℕ) : Nat.card (Forms d) = ReducedForms.count d := by
  rw [← Nat.card_congr (gaussEncoding d), card_positions]

theorem listed_value (d : ℕ) (hl : d ∈ ReducedForms.one ∨ d ∈ ReducedForms.two) :
    ReducedForms.fundamental d ∧ (Nat.card (Forms d) = 1 ↔ d ∈ ReducedForms.one) ∧
      (Nat.card (Forms d) = 2 ↔ d ∈ ReducedForms.two) := by
  have h := ReducedForms.listed d hl
  have hc := ReducedForms.classify d h.1 (by omega)
  rw [card_forms]
  exact ⟨h.1, hc.1, hc.2.1⟩

theorem byBound (d : ℕ) (h : ℕ) (hf : ReducedForms.fundamental d)
    (he : h = Nat.card (Forms d)) (tail : 1400 < d → 2 < h) :
    (h = 1 ↔ d ∈ ReducedForms.one) ∧ (h = 2 ↔ d ∈ ReducedForms.two) ∧
      (d ∉ ReducedForms.one → d ∉ ReducedForms.two → 3 ≤ h) := by
  by_cases hd : d ≤ 1400
  · rw [he, card_forms]
    exact ReducedForms.classify d hf hd
  have hh := tail (by omega)
  have hne : d ∉ ReducedForms.one ∧ d ∉ ReducedForms.two := by
    apply not_or.mp
    intro hm
    have := (ReducedForms.listed d hm).2
    omega
  simp [hne.1, hne.2]
  omega

theorem field_classification (K : Type*) [Field K] [NumberField K]
    (hf : ReducedForms.fundamental (NumberField.discr K).natAbs)
    (hg : Nonempty (ClassGroup (NumberField.RingOfIntegers K) ≃
      Forms (NumberField.discr K).natAbs))
    (ht : 1400 < (NumberField.discr K).natAbs → 2 < NumberField.classNumber K) :
    (NumberField.classNumber K = 1 ↔ (NumberField.discr K).natAbs ∈ ReducedForms.one) ∧
    (NumberField.classNumber K = 2 ↔ (NumberField.discr K).natAbs ∈ ReducedForms.two) ∧
    ((NumberField.discr K).natAbs ∉ ReducedForms.one →
      (NumberField.discr K).natAbs ∉ ReducedForms.two → 3 ≤ NumberField.classNumber K) := by
  obtain ⟨e⟩ := hg
  apply byBound _ _ hf _ ht
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

theorem ceilings (d h : ℕ) (hf : ReducedForms.fundamental d)
    (he : h = Nat.card (Forms d)) (tail : 1400 < d → 2 < h) :
    (h = 1 → d ≤ 163) ∧ (h ≤ 2 → d ≤ 427) := by
  have hc := byBound d h hf he tail
  constructor
  · intro e
    have hall : ReducedForms.one.all (fun n => n ≤ 163) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall d (hc.1.mp e))
  intro e
  by_contra hi
  have hx : d ∉ ReducedForms.one ∧ d ∉ ReducedForms.two :=
    not_or.mp fun hm => hi (ReducedForms.listed d hm).2
  have := hc.2.2 hx.1 hx.2
  omega

theorem attained :
    (ReducedForms.fundamental 163 ∧ Nat.card (Forms 163) = 1) ∧
    (ReducedForms.fundamental 427 ∧ Nat.card (Forms 427) = 2) := by
  have h₁ : 163 ∈ ReducedForms.one := by decide +kernel
  have h₂ : 427 ∈ ReducedForms.two := by decide +kernel
  have a := listed_value _ (.inl h₁)
  have b := listed_value _ (.inr h₂)
  exact ⟨⟨a.1, a.2.1.mpr h₁⟩, ⟨b.1, b.2.2.mpr h₂⟩⟩

def negative (xs : List ℕ) := xs.map fun (n : ℕ) => -(n : ℤ)

theorem signed_member (D : ℤ) (hn : D < 0) (xs : List ℕ) :
    D.natAbs ∈ xs ↔ D ∈ negative xs := by
  rw [negative, List.mem_map]
  constructor
  · exact fun hx => ⟨D.natAbs, hx, by omega⟩
  · rintro ⟨n, h, e⟩
    rwa [show D.natAbs = n by omega]

theorem signed_classification (K : Type*) [Field K] [NumberField K]
    (hn : NumberField.discr K < 0)
    (hf : ReducedForms.fundamental (NumberField.discr K).natAbs)
    (hg : Nonempty (ClassGroup (NumberField.RingOfIntegers K) ≃
      Forms (NumberField.discr K).natAbs))
    (ht : 1400 < (NumberField.discr K).natAbs → 2 < NumberField.classNumber K) :
    (NumberField.classNumber K = 1 ↔ NumberField.discr K ∈ negative ReducedForms.one) ∧
    (NumberField.classNumber K = 2 ↔ NumberField.discr K ∈ negative ReducedForms.two) ∧
    (NumberField.discr K ∉ negative ReducedForms.one →
      NumberField.discr K ∉ negative ReducedForms.two → 3 ≤ NumberField.classNumber K) := by
  simpa only [signed_member _ hn] using field_classification K hf hg ht

theorem sign_le_row (d a b : ℕ) (hb : b ≤ a) :
    ReducedForms.signs d a b ≤ ReducedForms.row d a a := by
  rw [row_sum]
  exact Finset.single_le_sum (f := fun j : Fin (a+1) => ReducedForms.signs d a j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨b,Nat.lt_succ_of_le hb⟩)

theorem principal (d : ℕ) (hf : ReducedForms.fundamental d) :
    1 ≤ ReducedForms.row d 1 1 := by
  have hm := hf.1
  by_cases ho : d % 4 = 3
  · apply le_trans _ (sign_le_row d 1 1 (by decide))
    have h : (d + 1) % 4 = 0 := by omega
    simp [ReducedForms.signs, h, show 4 ≤ d+1 by omega]
  · apply le_trans _ (sign_le_row d 1 0 (by decide))
    have h : d % 4 = 0 := by omega
    simp [ReducedForms.signs, h, show 4 ≤ d by omega]

/-- An interior form and its inverse in a row distinct from the principal row. -/
theorem split_obstruction {d p b : ℕ} (hf : ReducedForms.fundamental d)
    (hp : 2 ≤ p) (hb : 0 < b) (hlt : b < p) (hr : 4*p ∣ d+b*b)
    (hsmall : 4*p*p < d) : 3 ≤ Nat.card (Forms d) := by
  have hpd : p ≤ d := by nlinarith only [hp, hsmall]
  have hw : 2 ≤ ReducedForms.row d p p := by
    apply le_trans _ (sign_le_row d p b hlt.le)
    have hh : 4*p*p < d+b*b := by omega
    simp [ReducedForms.signs, Nat.dvd_iff_mod_eq_zero.mp hr, hb, hlt, hh, hh.le]
  rw [card_forms, ReducedForms.count, rows_sum]
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨p-1,by omega⟩
  have hn : i ≠ j := by
    intro he
    have : 0 = p-1 := congrArg Fin.val he
    omega
  have hs : ({i,j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_pair hn]
  change 3 ≤ ReducedForms.row d 1 1 + ReducedForms.row d (p-1+1) (p-1+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  exact Nat.add_le_add (principal d hf) hw

theorem square_lift (d b : ℕ) (hf : ReducedForms.fundamental d) (hb : b%2 = d%2) :
    4 ∣ d+b*b := by
  have hm := hf.1
  have hs := square_mod_four b
  have he : b*b%2 = b%2 := by
    rw [Nat.mul_mod]
    by_cases h : b%2 = 0
    · simp [h]
    · simp [show b%2 = 1 by omega]
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem odd_split {d p r : ℕ} (hf : ReducedForms.fundamental d)
    (hp : p.Prime) (ho : p ≠ 2) (hr : 0 < r) (hrp : r < p)
    (hq : p ∣ d+r*r) (hsmall : 4*p*p < d) : 3 ≤ Nat.card (Forms d) := by
  have hop := hp.odd_of_ne_two ho
  have h2 := Nat.coprime_two_left.mpr hop
  have h4 : Nat.Coprime 4 p := h2.mul_left h2
  by_cases e : r%2 = d%2
  · exact split_obstruction hf hp.two_le hr hrp
      (h4.mul_dvd_of_dvd_of_dvd (square_lift d r hf e) hq) hsmall
  have hp2 := Nat.odd_iff.mp hop
  have hq' : p ∣ d+(p-r)*(p-r) := by
    have aux (s : ℕ) : d+s*s+(s+r)*(r+r) = d+r*r+(s+r)*(s+r) := by ring
    have hx := aux (p-r)
    rw [Nat.sub_add_cancel hrp.le] at hx
    apply (Nat.dvd_add_iff_left (dvd_mul_right p (r+r))).mpr
    rw [hx]
    exact dvd_add hq (dvd_mul_right p p)
  exact split_obstruction hf hp.two_le (Nat.sub_pos_of_lt hrp) (by omega)
    (h4.mul_dvd_of_dvd_of_dvd (square_lift d (p-r) hf (by omega)) hq') hsmall

theorem dyadic_split {d : ℕ} (hf : ReducedForms.fundamental d) (hr : d % 8 = 7)
    (hd : 16 < d) : 3 ≤ Nat.card (Forms d) := by
  apply split_obstruction (p := 2) (b := 1) hf (by decide) (by decide) (by decide) _ hd
  omega

end EffectiveDiscriminantsAndMalle.QuadraticClassification

#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.fundamental_iff
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.first_bound
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.position_iff
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.row_sum
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.row_vanishes
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.rows_sum
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.card_positions
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.square_mod_four
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.primitive
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.card_forms
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.listed_value
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.byBound
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.field_classification
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.ceilings
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.attained
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.signed_member
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.signed_classification
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.sign_le_row
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.principal
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.split_obstruction
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.square_lift
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.odd_split
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.dyadic_split
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.Reduced
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.Forms
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.positions
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.toForm
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.toPosition
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.gaussEncoding
#print axioms EffectiveDiscriminantsAndMalle.QuadraticClassification.negative
