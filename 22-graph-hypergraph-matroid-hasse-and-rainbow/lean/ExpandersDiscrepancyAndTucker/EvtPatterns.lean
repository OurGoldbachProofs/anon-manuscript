module
public import ExpandersDiscrepancyAndTucker.EvtThreshold

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

variable {I : Type*} [DecidableEq I] [Fintype I]
variable (E : I → Finset V)

/-- Two constraints are neighbors exactly when they are distinct and share a variable. -/
def overlap : Net I where
  adj i := univ.filter fun j => j ≠ i ∧ ¬ Disjoint (E i) (E j)
  symm := by
    intro i j
    simp [ne_comm, disjoint_comm]
  self := by simp

def readBits (U : Finset V) (x : V → Bool) : U → Bool := fun i => x i

def overwrite (U : Finset V) (x : V → Bool) (u : U → Bool) : V → Bool :=
  fun i => if hi : i ∈ U then u ⟨i,hi⟩ else x i

@[simp] theorem read_overwrite (U : Finset V) (x : V → Bool) (u : U → Bool) :
    readBits U (overwrite U x u) = u := by
  funext i
  simp [readBits,overwrite]

theorem read_off {U S : Finset V} (hd : Disjoint U S) (x : V → Bool) (u : U → Bool) :
    readBits S (overwrite U x u) = readBits S x := by
  funext i
  simp [readBits, overwrite, disjoint_right.1 hd i.2]

def swapBits (U : Finset V) : Equiv.Perm ((V → Bool) × (U → Bool)) :=
  let f := fun y : (V → Bool) × (U → Bool) => (overwrite U y.1 y.2, readBits U y.1)
  have h : Function.Involutive f := by
    rintro ⟨x,u⟩
    simp only [f, read_overwrite, Prod.mk.injEq, and_true]
    funext i
    by_cases hi : i ∈ U <;> simp [overwrite,readBits,hi]
  ⟨f,f,h,h⟩

variable [Fintype V]

theorem localMass (U : Finset V) (B : Finset (U → Bool)) (f : (V → Bool) → ℝ)
    (h : ∀ x u, f (overwrite U x u) = f x) :
    (∑ x, if readBits U x ∈ B then f x else 0) = ((#B : ℝ) / (2:ℝ)^#U) * ∑ x, f x := by
  have k := Fintype.sum_equiv (swapBits U)
    (fun y => if y.2 ∈ B then f y.1 else 0)
    (fun y => if readBits U y.1 ∈ B then f y.1 else 0) (by
      rintro ⟨x,u⟩
      change (if u ∈ B then f x else 0) = if readBits U (overwrite U x u) ∈ B then
        f (overwrite U x u) else 0
      rw [read_overwrite,h])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at k
  have line (x : V → Bool) : (∑ y : U → Bool, if y ∈ B then f x else 0) =
      (#B : ℝ) * f x := by rw [← sum_filter]; simp
  simp only [line, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum] at k
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact k.symm

variable (B : ∀ i, Finset (E i → Bool))

def bits : Law I (V → Bool) where
  space := univ
  wt _ := (↑(Fintype.card (V → Bool)) : ℝ)⁻¹
  occ x := univ.filter fun i => readBits (E i) x ∈ B i
  nonneg := by intros; positivity
  unit := by simp

theorem bit_step (i : I) (S : Finset I) (hi : i ∉ S)
    (hd : Disjoint S ((overlap E).adj i)) :
    clearMass (bits E B) (insert i S) =
      (1 - (#(B i) : ℝ)/(2:ℝ)^#(E i)) * clearMass (bits E B) S := by
  let L := bits E B
  let f := fun x => if Disjoint (L.occ x) S then L.wt x else 0
  have h (x : V → Bool) (u : E i → Bool) : f (overwrite (E i) x u) = f x := by
    have he : Disjoint (L.occ (overwrite (E i) x u)) S ↔ Disjoint (L.occ x) S := by
      simp only [disjoint_right]
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      have hj' : j ≠ i := ne_of_mem_of_not_mem hj hi
      have hd' := disjoint_left.1 hd hj
      simp [overlap, hj'] at hd'
      simp [L,bits, read_off hd']
    simp only [f,he]
    rfl
  have k := localMass (E i) (B i) f h
  rw [sub_mul, one_mul]
  change _ = (∑ x, f x) - ((#(B i) : ℝ)/(2:ℝ)^#(E i)) * ∑ x, f x
  rw [← k, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [disjoint_insert_right, f, L, bits, mem_filter, mem_univ, true_and]
  split_ifs <;> grind

theorem bit_hit (i : I) : hit (bits E B) i = (#(B i) : ℝ)/(2:ℝ)^#(E i) := by
  rw [hit, show ({i} : Finset I) = insert i ∅ by rfl,
    bit_step E B i ∅ (by simp) (by simp), clearMass_empty, mul_one, sub_sub_cancel]

theorem bit_dep : dependency (overlap E) (bits E B) := by
  intro i S hi hd
  rw [bit_hit,bit_step E B i S hi hd]

theorem avoidPatterns {d k b : ℕ} (hd : ∀ i, #((overlap E).adj i) ≤ d)
    (hk : ∀ i, #(E i) = k) (hb : ∀ i, #(B i) ≤ b)
    (bound : Real.exp 1 * b * (d + 1) ≤ (2:ℝ)^k ∨
      (2 ≤ d ∧ b / (2:ℝ)^k ≤ critical d)) :
    ∃ x : V → Bool, ∀ i, readBits (E i) x ∉ B i := by
  have upper (i : I) : hit (bits E B) i ≤ b / (2:ℝ)^k := by
    rw [bit_hit,hk]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb i) (by positivity)
  have ok : 0 < clearMass (bits E B) univ := by
    rcases bound with h | ⟨h,h'⟩
    · apply symmetricLemma _ _ hd (bit_dep E B)
      intro i
      calc
        _ ≤ Real.exp 1 * (b/(2:ℝ)^k) * (d + 1) := by gcongr; exact upper i
        _ ≤ 1 := by rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_one (by positivity)]; exact h
    · have pos := degreeThreshold (overlap E) (fun _ => b / (2:ℝ)^k) h hd (fun _ => h')
      exact (pos _).trans_le
        (shearerLower _ _ _ (by intro; positivity) (bit_dep E B) upper pos univ)
  by_contra! bad
  have hz : clearMass (bits E B) univ = 0 := by
    refine sum_eq_zero fun x _ => ?_
    obtain ⟨i,hi⟩ := bad x
    rw [ite_eq_right (not_disjoint_iff.2 ⟨i, by simp [bits,hi], mem_univ _⟩)]
  exact ok.ne hz.symm

/-- A clause is encoded by its support and its unique falsifying bit assignment. -/
theorem sat {d k : ℕ} (a : ∀ i, E i → Bool)
    (hd : ∀ i, #((overlap E).adj i) ≤ d) (hk : ∀ i, #(E i) = k)
    (bound : Real.exp 1 * (d + 1) ≤ (2:ℝ)^k ∨
      (2 ≤ d ∧ 1 / (2:ℝ)^k ≤ critical d)) :
    ∃ x : V → Bool, ∀ i, ∃ j : E i, x j ≠ a i j := by
  obtain ⟨x,hx⟩ := avoidPatterns E (fun i => {a i}) hd hk
    (b := 1) (by simp) (by simpa using bound)
  refine ⟨x, fun i => ?_⟩
  by_contra! h
  exact hx i (mem_singleton.2 (funext h))

theorem twoColor {d k : ℕ} (hd : ∀ i, #((overlap E).adj i) ≤ d) (hk : ∀ i, #(E i) = k)
    (bound : Real.exp 1 * 2 * (d + 1) ≤ (2:ℝ)^k ∨
      (2 ≤ d ∧ 2 / (2:ℝ)^k ≤ critical d)) :
    ∃ x : V → Bool, ∀ i, (∃ j ∈ E i, x j = true) ∧ (∃ j ∈ E i, x j = false) := by
  let bad (i : I) : Finset (E i → Bool) := {fun _ => false, fun _ => true}
  have hb (i : I) : #(bad i) ≤ 2 := (card_insert_le ..).trans (by simp)
  obtain ⟨x,hx⟩ := avoidPatterns E bad hd hk hb (by simpa)
  refine ⟨x, fun i => ?_⟩
  constructor
  · by_contra! h
    apply hx i
    apply mem_insert.2
    left
    funext j
    exact Bool.eq_false_iff.2 (h j j.2)
  · by_contra! h
    apply hx i
    apply mem_insert.2
    right
    apply mem_singleton.2
    funext j
    exact Bool.eq_true_of_not_eq_false (h j j.2)

end ExpandersDiscrepancyAndTucker.Events
