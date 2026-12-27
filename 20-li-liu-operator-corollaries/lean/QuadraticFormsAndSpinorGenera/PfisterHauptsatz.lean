import QuadraticFormsAndSpinorGenera.PfisterWitt
import QuadraticFormsAndSpinorGenera.WittDecomposition
import QuadraticFormsAndSpinorGenera.SubformGeneric
import QuadraticFormsAndSpinorGenera.Level

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Pfister

noncomputable section

universe u v
variable {K : Type u} [Field K]

open Cassels Module

variable {n : ℕ} {E : Type*} [Field E]

/-- A nonzero scalar and the binary tensor parameters. -/
abbrev Generator (K : Type u) [Field K] (n : ℕ) := Kˣ × (Fin n → Kˣ)

def scaled (g : Generator K n) : Space K where
  ι := Index n
  a := fun i => (g.1 : K) * coeff g.2 i
  nz := fun i => mul_ne_zero g.1.ne_zero (weight g.2 i).ne_zero

def liftGenerator (e : K →+* E) (g : Generator K n) : Generator E n :=
  (Units.map e.toMonoidHom g.1, fun i => Units.map e.toMonoidHom (g.2 i))

theorem lifted (e : K →+* E) (g : Generator K n) :
    (scaled g).extend e = scaled (liftGenerator e g) := by
  have h : e ∘ (fun i => (g.1 : K) * coeff g.2 i) =
      fun i => ((liftGenerator e g).1 : E) * coeff (liftGenerator e g).2 i := by
    funext i
    simp only [Function.comp_apply, map_mul, liftGenerator, Units.coe_map, coeff_map]
    rfl
  simp only [scaled, Space.extend, h]

theorem scale_negative (g : Generator K n) :
    scaled (-g.1,g.2) = (scaled g).minus := by
  have h : (fun i => ((-g.1 : Kˣ) : K) * coeff g.2 i) =
      (fun i => -((g.1 : K) * coeff g.2 i)) := by simp only [Units.val_neg, neg_mul]
  simp only [scaled, Space.minus, h]

theorem scaled_eval (g : Generator K n) (x : Index n → K) :
    (scaled g).eval x = (g.1 : K) * form g.2 x := by
  change (∑ i, (g.1 : K) * coeff g.2 i * x i ^ 2) = _
  rw [form_apply, Finset.mul_sum]
  simp only [mul_assoc]

variable [NeZero (2 : K)]

theorem scaled_isotropic (g : Generator K n) (h : ¬ Anis (coeff g.2)) :
    cls (scaled g) = 0 := by
  have hi : ¬ (form g.2).Anisotropic := by
    intro ha
    apply h
    intro x hx
    apply ha
    exact Eq.trans (form_apply _ _) hx
  obtain ⟨S,hd,hs⟩ := (isotropic_hyperbolic g.2 hi).hyperbolic
  refine class_zero.mpr ⟨S,hd,fun x hx => ?_⟩
  exact (scaled_eval g x).trans (by rw [hs x hx, mul_zero])

/-- The additive description by finite sums of general n-fold Pfister classes. -/
def power (K : Type u) [Field K] [NeZero (2 : K)] (n : ℕ) : AddSubgroup (Witt K) where
  carrier := {w | ∃ l : List (Generator K n), (l.map fun g => cls (scaled g)).sum = w}
  zero_mem' := ⟨[], rfl⟩
  add_mem' := by
    rintro x y ⟨l,rfl⟩ ⟨r,rfl⟩
    exact ⟨l ++ r, by rw [List.map_append, List.sum_append]⟩
  neg_mem' := by
    rintro x ⟨l,rfl⟩
    refine ⟨l.map (fun g => (-g.1,g.2)), ?_⟩
    rw [List.sum_neg, List.map_map, List.map_map]
    simp only [Function.comp_def, scale_negative, class_minus]

theorem power_eq_closure (n : ℕ) : power K n =
    AddSubgroup.closure (Set.range (fun g : Generator K n => cls (scaled g))) := by
  apply le_antisymm
  · rintro x ⟨l,rfl⟩
    apply AddSubgroup.list_sum_mem
    intro w hw
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw
    exact AddSubgroup.subset_closure ⟨g,rfl⟩
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨[g], by rw [List.map_singleton, List.sum_singleton]⟩

theorem empty_class (X : Space K) (h : Fintype.card X.ι = 0) : cls X = 0 := by
  have hh := Fintype.card_eq_zero_iff.mp h
  refine class_zero.mpr ⟨⊥, by rw [finrank_pi,h]; exact Nat.zero_le _, fun x hx => ?_⟩
  simp [Space.eval, diag]

theorem peel (X : Space K) :
    ∃ Y : Space K, Anis Y.a ∧ Fintype.card Y.ι ≤ Fintype.card X.ι ∧ cls X = cls Y := by
  obtain ⟨ι,f,b,m,T,hb,he⟩ := decompose X.a X.nz
  let Y : Space K := ⟨ι,b,coeff_nonzero hb⟩
  refine ⟨Y,hb,?_,class_eq.mpr ?_⟩
  · have eq := T.finrank_eq
    rw [finrank_prod,finrank_pi,finrank_pi] at eq
    change Fintype.card ι ≤ _
    omega
  · let H := (Fin m → K) × (Fin m → K)
    let R := fun z : H => ∑ i, z.1 i * z.2 i
    have hr : SplitHyperbolic R := ⟨m, LinearEquiv.refl K _, fun _ => rfl⟩
    let V := (LinearEquiv.prodAssoc K (ι → K) (ι → K) H).trans
      ((LinearEquiv.refl K _).prodCongr (LinearEquiv.prodComm K _ _))
    let U := (V.trans (LinearEquiv.prodAssoc K _ _ _).symm).trans
      (T.symm.prodCongr (LinearEquiv.refl K (ι → K)))
    refine transport U (orthogonal (Same.refl Y) hr.hyperbolic) ?_
    rintro ⟨⟨x,y⟩,z⟩ hz
    change diag b x - diag b y + R z = 0 at hz
    change diag X.a (T.symm (x,z)) - diag b y = 0
    rw [he, T.apply_symm_apply]
    change diag b x + R z - diag b y = 0
    linear_combination hz

theorem isotropic_over [NeZero (2 : E)] (g : Generator K n) (e : K →+* E)
    (h : ¬ Anis (e ∘ coeff g.2)) : scalarExtension e (cls (scaled g)) = 0 := by
  rw [scalar_class, lifted]
  apply scaled_isotropic
  simp only [liftGenerator, coeff_map, h, not_false_eq_true]

theorem extend_sum [NeZero (2 : E)] (e : K →+* E) (l : List (Generator K n)) :
    scalarExtension e (l.map fun g => cls (scaled g)).sum =
      ((l.map (liftGenerator e)).map fun g => cls (scaled g)).sum := by
  rw [map_list_sum, List.map_map, List.map_map]
  simp only [Function.comp_def, scalar_class, lifted]

/-- Simultaneous induction over fields in one universe. At each stage the
anisotropic kernel is taken afresh, also after scalar extension. -/
def ShortZero (n r : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [NeZero (2 : F)] (X : Space F),
    Fintype.card X.ι < 2 ^ n → ∀ l : List (Generator F n), l.length = r →
      cls X = (l.map fun g => cls (scaled g)).sum → cls X = 0

theorem short_base (n : ℕ) : ShortZero.{u} n 0 := by
  intro F _ _ X _ l hl he
  rw [List.length_eq_zero_iff.mp hl] at he
  exact he

theorem short_step {r : ℕ} (ih : ShortZero.{u} n r) : ShortZero.{u} n (r+1) := by
  intro F _ _ X hX l hl he
  obtain ⟨Y,ha,hd,hc⟩ := peel X
  have hy := hd.trans_lt hX
  by_contra hn
  have hpos : 0 < Fintype.card Y.ι := by
    by_contra! hz
    exact hn (hc.trans (empty_class Y (Nat.eq_zero_of_le_zero hz)))
  have hne : Nonempty Y.ι := Fintype.card_pos_iff.mp hpos
  cases l with
  | nil => simp at hl
  | cons g tail =>
    rw [List.length_cons, Nat.succ.injEq] at hl
    rw [List.map_cons, List.sum_cons] at he
    by_cases hb : Anis (coeff g.2)
    · have hk : 2 ≤ Fintype.card (Index n) := by rw [card_index]; omega
      obtain ⟨L,inst,hL,e,hi,hdim⟩ := generic_split Y.a (coeff g.2) ha hb hk
      have hs := congrArg (scalarExtension e) (hc.symm.trans he)
      rw [scalar_class, map_add, isotropic_over g e hi, zero_add, extend_sum] at hs
      have hz := ih L (Y.extend e) hy (tail.map (liftGenerator e)) (by rwa [List.length_map]) hs
      have le := hdim (class_zero.mp hz)
      rw [card_index] at le
      exact Nat.not_le_of_lt hy le
    · rw [scaled_isotropic g hb, zero_add] at he
      exact hn (ih F X hX tail hl he)

theorem short_zero (n r : ℕ) : ShortZero.{u} n r := by
  induction r with
  | zero => exact short_base n
  | succ r ih => exact short_step ih

theorem short_hyperbolic (X : Space K) (h : cls X ∈ power K n)
    (hd : Fintype.card X.ι < 2 ^ n) : Hyperbolic X.eval := by
  obtain ⟨l,hl⟩ := h
  exact class_zero.mp (short_zero n l.length K X hd l rfl hl.symm)

/-- Arason–Pfister Hauptsatz for all powers and all fields of characteristic
different from two. Nonzero means positive dimension. -/
theorem hauptSatz (X : Space K) (ha : Anis X.a) (hn : 0 < Fintype.card X.ι)
    (h : cls X ∈ power K n) : 2 ^ n ≤ Fintype.card X.ι := by
  by_contra! hd
  exact hn.ne' (hyperbolic_anisotropic X.a (short_hyperbolic X h hd) ha)

theorem six_not_in_cube (X : Space K) (ha : Anis X.a) (hd : Fintype.card X.ι = 6) :
    cls X ∉ power K 3 := by
  intro h
  have hh := hauptSatz X ha (by omega) h
  rw [hd] at hh
  exact (by decide +kernel : ¬ 2 ^ 3 ≤ (6 : ℕ)) hh

variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Coordinate-free membership. The choice of an orthogonal basis is immaterial. -/
def Coordinates (q : QuadraticForm K V) (X : Space K) : Prop :=
  ∃ e : V ≃ₗ[K] (X.ι → K), ∀ v, q v = X.eval (e v)

def InPower (q : QuadraticForm K V) (n : ℕ) : Prop :=
  ∃ X : Space K, Coordinates q X ∧ cls X ∈ power K n

theorem class_unique {q : QuadraticForm K V} {X Y : Space K}
    (hx : Coordinates q X) (hy : Coordinates q Y) : cls X = cls Y := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  apply class_eq.mpr
  apply Same.of_equiv (e.symm.trans f)
  intro x
  rw [LinearEquiv.trans_apply, ← hf, he, e.apply_symm_apply]

variable [FiniteDimensional K V]

theorem coordinates_exist (q : QuadraticForm K V) (ha : q.Anisotropic) :
    ∃ X : Space K, Coordinates q X := by
  let _ := invertibleOfNonzero (NeZero.ne (2 : K))
  obtain ⟨w,⟨T⟩⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate'
    q (q.separatingLeft_of_anisotropic ha)
  let X : Space K := ⟨Fin (finrank K V),fun i => w i,fun i => (w i).ne_zero⟩
  refine ⟨X,T.toLinearEquiv,fun v => ?_⟩
  rw [← T.map_app, QuadraticMap.weightedSumSquares_apply]
  change (∑ i, (w i : K) * (T v i * T v i)) = ∑ i, (w i : K) * T v i ^ 2
  simp only [sq]

theorem arason_pfister [Nontrivial V] (q : QuadraticForm K V)
    (ha : q.Anisotropic) (h : InPower q n) : 2 ^ n ≤ finrank K V := by
  obtain ⟨X,⟨e,he⟩,hh⟩ := h
  have hd : finrank K V = Fintype.card X.ι := e.finrank_eq.trans (finrank_pi _)
  rw [hd]
  apply hauptSatz X _ (hd ▸ finrank_pos (R := K) (M := V)) hh
  intro x hx
  have hz : q (e.symm x) = 0 := by rw [he,e.apply_symm_apply]; exact hx
  exact e.symm.injective ((ha _ hz).trans (map_zero _).symm)

theorem sharp (n : ℕ) : ∃ X : Space ℚ, Anis X.a ∧
    Fintype.card X.ι = 2 ^ n ∧ cls X ∈ power ℚ n := by
  let g : Generator ℚ n := (1,fun _ => -1)
  refine ⟨scaled g,?_,card_index n,⟨[g],by rw [List.map_singleton,List.sum_singleton]⟩⟩
  intro x hx
  have hz : (∑ i : Index n, x i ^ 2) = 0 := by
    change (∑ i : Index n, ((1 : ℚˣ) : ℚ) *
      coeff (fun _ : Fin n => (-1 : ℚˣ)) i * x i ^ 2) = 0 at hx
    simpa only [all_ones,Units.val_one,one_mul] using hx
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (x j))).mp hz i (Finset.mem_univ _))

/-- On regular spaces the index criterion gives an actual hyperbolic basis. -/
theorem split_regular (X : Space K) : cls X = 0 ↔ SplitHyperbolic X.eval := by
  refine ⟨?_, fun h => class_zero.mpr h.hyperbolic⟩
  intro hz
  obtain ⟨ι,f,b,m,T,hb,he⟩ := decompose X.a X.nz
  let H := (Fin m → K) × (Fin m → K)
  let R := fun z : H => ∑ i, z.1 i * z.2 i
  have hr : SplitHyperbolic R := ⟨m, LinearEquiv.refl K _, fun _ => rfl⟩
  have hu : Hyperbolic (diag b) := by
    apply hyperbolic_cancel _ _ _ hr
    refine transport T (class_zero.mp hz) ?_
    intro x hx
    exact (he x).symm.trans hx
  have := Fintype.card_eq_zero_iff.mp (hyperbolic_anisotropic b hu hb)
  refine ⟨m,T.trans LinearEquiv.uniqueProd, fun x => ?_⟩
  have h₀ : diag b (T x).1 = 0 := by simp [diag]
  exact (he x).trans (by rw [h₀,zero_add]; rfl)

omit [FiniteDimensional K V] in
theorem short_split (q : QuadraticForm K V) (h : InPower q n)
    (hd : finrank K V < 2 ^ n) : SplitHyperbolic q := by
  obtain ⟨X,⟨T,ht⟩,hx⟩ := h
  rw [T.finrank_eq,finrank_pi] at hd
  obtain ⟨m,U,hu⟩ := (split_regular X).mp (class_zero.mpr (short_hyperbolic X hx hd))
  exact ⟨m,T.trans U,fun x => (ht x).trans (hu (T x))⟩

theorem intersection_zero (w : Witt K) (h : ∀ i, w ∈ power K i) : w = 0 := by
  obtain ⟨X,rfl⟩ := repr_exists w
  exact class_zero.mpr (short_hyperbolic X (h _) Nat.lt_two_pow_self)

theorem generator_mem (g : Generator K n) : cls (scaled g) ∈ power K n :=
  ⟨[g],by rw [List.map_singleton, List.sum_singleton]⟩

theorem generator_step (a : Kˣ) (c : Fin (n+1) → Kˣ) :
    cls (scaled (a,c)) =
      cls (scaled (a,fun i : Fin n => c i.succ)) +
      cls (scaled (-a * c 0,fun i : Fin n => c i.succ)) := by
  let d : Fin n → Kˣ := fun i => c i.succ
  let X := scaled (a,d)
  let Y := scaled (-a * c 0,d)
  rw [← class_join, class_eq]
  apply Same.of_equiv ((splitIndex K n).trans (block X Y).symm)
  intro v
  let w := splitIndex K n v
  refine (scaled_eval (a,c) v).trans (Eq.trans ?_ (eval_unblock X Y w).symm)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (scaled_eval (a,d) w.1) (scaled_eval (-a*c 0,d) w.2)).symm
  change (a : K) * form c v =
    (a : K) * form d w.1 + ((-a*c 0 : Kˣ) : K) * form d w.2
  have hs : form c v = form d w.1 - (c 0 : K) * form d w.2 :=
    (form_succ c v).trans (double_apply _ _ _)
  rw [hs,Units.val_mul,Units.val_neg]
  ring

theorem power_antitone (K : Type u) [Field K] [NeZero (2 : K)] :
    Antitone (power K) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [power_eq_closure, AddSubgroup.closure_le]
  rintro _ ⟨⟨a,c⟩,rfl⟩
  change cls (scaled (a,c)) ∈ power K n
  rw [generator_step]
  exact (power K n).add_mem (generator_mem _) (generator_mem _)

theorem strict_powers (n : ℕ) : power ℚ (n+1) < power ℚ n := by
  refine lt_of_le_not_ge (power_antitone ℚ (Nat.le_succ _)) ?_
  intro le
  obtain ⟨X,ha,hd,hm⟩ := sharp n
  have hp : 0 < Fintype.card X.ι := hd.symm ▸ Nat.two_pow_pos _
  have hc := hauptSatz X ha hp (le hm)
  rw [hd] at hc
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)).not_ge hc

theorem reindex {ι : Type} [Fintype ι] (X : Space K) (e : ι ≃ X.ι)
    (Y : Space K) (f : Y.ι ≃ ι) (h : ∀ i, Y.a i = X.a (e (f i))) :
    cls X = cls Y := by
  apply class_eq.mpr
  apply Same.of_equiv (LinearEquiv.funCongrLeft K K (f.trans e))
  intro x
  exact (Fintype.sum_equiv (f.trans e) _ _ (fun i => by
    change Y.a i * x (e (f i)) ^ 2 = X.a (e (f i)) * x (e (f i)) ^ 2
    rw [h])).symm

theorem small_block (X : Space K) (hn : n ≤ 1) (hd : Fintype.card X.ι = 2 ^ n) :
    cls X ∈ power K n := by
  let e := Fintype.equivOfCardEq ((card_index n).trans hd.symm)
  let w := fun i => Units.mk0 (X.a (e i)) (X.nz (e i))
  have hw : ∃ g : Generator K n, ∀ i : Index n, (scaled g).a i = X.a (e i) := by
    interval_cases n
    · refine ⟨(w (),Fin.elim0),fun i => ?_⟩
      cases i
      exact mul_one _
    · refine ⟨(w (Sum.inl ()),fun _ => -w (Sum.inr ()) / w (Sum.inl ())),fun i => ?_⟩
      change Unit ⊕ Unit at i
      cases i with
      | inl j => cases j; exact mul_one _
      | inr j =>
        cases j
        let a := w (Sum.inl ())
        let b := w (Sum.inr ())
        change (a : K) * ((-(-b / a) * 1 : Kˣ) : K) = (b : K)
        rw [mul_one,← Units.val_mul,neg_div,neg_neg,mul_div_cancel]
  obtain ⟨g,hg⟩ := hw
  rw [reindex X e (scaled g) (Equiv.refl _) hg]
  exact generator_mem _

theorem blocks (X : Space K) (hn : n ≤ 1) {m : ℕ} (hd : Fintype.card X.ι = m * 2 ^ n) :
    cls X ∈ power K n := by
  induction m generalizing X with
  | zero =>
    rw [zero_mul] at hd
    rw [empty_class X hd]
    exact (power K n).zero_mem
  | succ m ih =>
    let e : (Fin (m*2^n) ⊕ Fin (2^n)) ≃ X.ι :=
      Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
        hd,Nat.succ_mul])
    let Y : Space K := ⟨Fin (m*2^n),fun i => X.a (e (Sum.inl i)),fun _ => X.nz _⟩
    let Z : Space K := ⟨Fin (2^n),fun i => X.a (e (Sum.inr i)),fun _ => X.nz _⟩
    have eq := reindex X e (Y.join Z) (Equiv.refl _) (fun i => by cases i <;> rfl)
    rw [eq,class_join]
    exact (power K n).add_mem (ih Y (Fintype.card_fin _)) (small_block Z hn (Fintype.card_fin _))

theorem power_zero : power K 0 = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨X,rfl⟩ := repr_exists w
  exact blocks (m := Fintype.card X.ι) X (by decide) (by simp)

theorem even_sum (l : List (Generator K 1)) :
    ∃ Y : Space K, Even (Fintype.card Y.ι) ∧ cls Y = (l.map fun g => cls (scaled g)).sum := by
  induction l with
  | nil => exact ⟨Space.empty K, by change Even (Fintype.card Empty); simp, rfl⟩
  | cons g l ih =>
    obtain ⟨Z,hz,he⟩ := ih
    refine ⟨(scaled g).join Z,?_,?_⟩
    · change Even (Fintype.card (Index 1 ⊕ Z.ι))
      rw [Fintype.card_sum,card_index]
      exact (show Even (2 ^ 1 : ℕ) by decide).add hz
    · rw [class_join,he,List.map_cons,List.sum_cons]

/-- The first power is exactly the fundamental ideal of even-dimensional classes. -/
theorem power_one (X : Space K) : cls X ∈ power K 1 ↔ Even (Fintype.card X.ι) := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨Y,hy,he⟩ := even_sum l
    have hh : Same X Y := class_eq.mp (hl.symm.trans he.symm)
    obtain ⟨m,T,_⟩ := (split_regular _).mp (class_zero.mpr (Same.join_minus.mp hh))
    have eq := T.finrank_eq
    rw [finrank_pi,finrank_prod,finrank_pi,Fintype.card_fin] at eq
    change Fintype.card (X.ι ⊕ Y.ι) = _ at eq
    rw [Fintype.card_sum] at eq
    rw [Nat.even_iff] at hy ⊢
    omega
  · rintro ⟨m,hm⟩
    exact blocks (m := m) X (by decide) (by rw [hm,pow_one,mul_two])

end
end Pfister
end QuadraticFormsAndSpinorGenera
