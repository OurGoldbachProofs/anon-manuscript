import NonSplitAllGenusTwist.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Cycles
open Module LinearMap Finset
noncomputable section
variable {ι : Type}

/-- First letter of each cycle, followed by the common flip bit. -/
abbrev State (ι : Type) := (ι → F) × F

def letter (x : State ι) (i : ι) (j : ℕ) : F := x.1 i + j * x.2

theorem solution (v : ι → ℕ → F) (c : F) :
    (∀ i j, v i (j+1) = v i j + c) ↔
    ∀ i j, v i j = letter ((fun k => v k 0), c) i j := by
  constructor
  · intro h i j
    induction j with
    | zero => simp [letter]
    | succ j ih => rw [h,ih]; simp [letter,add_mul,add_assoc]
  intro h i j
  rw [h,h i j]
  simp [letter,add_mul,add_assoc]

theorem closes (d : ι → ℕ) (x : State ι) :
    (∀ i, letter x i (d i) = letter x i 0) ↔
    (∀ i, Even (d i)) ∨ x.2 = 0 := by
  have eq (n : ℕ) : (n : F) = 0 ↔ Even n := by
    rw [ZMod.natCast_eq_zero_iff,even_iff_two_dvd]
  simp only [letter,Nat.cast_zero,zero_mul,add_zero,add_eq_left,mul_eq_zero,eq]
  grind

theorem pairs (x : State ι) (i : ι) (n : ℕ) :
    ∑ j ∈ range (2*n), letter x i j = (n : F) * x.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih]
    simp only [letter,Nat.cast_add,Nat.cast_one]
    ring_nf
    simp [F,show (2 : ZMod 2) = 0 by decide]

variable [Fintype ι]

def parity (d : ι → ℕ) : State ι →ₗ[F] F where
  toFun x := ∑ i, ∑ j ∈ range (d i), letter x i j
  map_add' := by
    intro x y
    simp [letter,mul_add,add_add_add_comm,sum_add_distrib]
  map_smul' := by
    intro a x
    simp [letter,mul_sum,mul_add,mul_left_comm]

def stable (d : ι → ℕ) : Submodule F (State ι) := by
  classical
  exact if ∀ i, Even (d i) then ⊤ else ker (LinearMap.snd F (ι → F) F)

def words (d : ι → ℕ) := stable d ⊓ ker (parity d)

theorem represents (d : ι → ℕ) (x : State ι) :
    x ∈ words d ↔ (∀ i, letter x i (d i) = letter x i 0) ∧
      ∑ i, ∑ j ∈ range (d i), letter x i j = 0 := by
  classical
  rw [closes,words,Submodule.mem_inf,stable,mem_ker]
  by_cases h : ∀ i, Even (d i)
  · simp [h,parity]
  simp [h,parity]

def base (ι : Type) : State ι := (fun _ => 1, 0)

theorem no_flip (d : ι → ℕ) (x : ι → F) :
    parity d (x,0) = ∑ i, (d i : F) * x i := by
  simp [parity,letter]

theorem constant (d : ι → ℕ) (h : Even (∑ i, d i)) : base ι ∈ words d := by
  have hc : ((∑ i, d i : ℕ) : F) = 0 := by
    rw [ZMod.natCast_eq_zero_iff,← even_iff_two_dvd]
    exact h
  rw [represents,closes]
  refine ⟨Or.inr rfl,?_⟩
  change parity d ((fun _ => 1),0) = 0
  simpa [no_flip] using (show parity d ((fun _ => 1),0) = 0 by
    rw [no_flip]; simpa using hc)

theorem weight_even (d : ι → ℕ) {g : ℕ} (h : ∑ i, d i = 2*g + 2)
    (he : ∀ i, Even (d i)) (x : State ι) :
    parity d x = ((g+1 : ℕ) : F)*x.2 := by
  choose k hk using he
  have hd (i : ι) : d i = 2*k i := by rw [two_mul,hk]
  simp_rw [hd] at h
  rw [← mul_sum] at h
  have hs : ∑ i, k i = g+1 := by omega
  change (∑ i, ∑ j ∈ range (d i), letter x i j) = _
  simp_rw [hd,pairs]
  rw [← sum_mul,← Nat.cast_sum,hs]

theorem rigid (d : ι → ℕ) (h : ¬ ∀ i, Even (d i)) :
    finrank F (words d) + 1 = Fintype.card ι := by
  classical
  have hr : finrank F (stable d) = Fintype.card ι := by
    rw [stable, ite_eq_right h]
    have h₁ := (LinearMap.snd F (ι → F) F).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (fun y => ⟨(0,y),rfl⟩),finrank_top,
      finrank_self,finrank_prod,finrank_self,finrank_pi] at h₁
    rw [Nat.add_comm] at h₁
    exact Nat.add_right_cancel h₁
  rw [← hr]
  apply hyperplane
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hn : ¬ ∀ i, Even (d i) := fun e => hi (e i)
  intro le
  have hh : (Pi.single i 1, (0 : F)) ∈ stable d := by rw [stable,ite_eq_right hn]; exact mem_ker.mpr rfl
  have hh' := mem_ker.mp (le hh)
  rw [no_flip] at hh'
  have hz : (d i : F) = 0 := by simpa [Pi.single_apply] using hh'
  exact hi (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hz))

theorem free (d : ι → ℕ) {g : ℕ} (h : ∑ i, d i = 2*g+2) (he : ∀ i, Even (d i)) :
    finrank F (words d) = Fintype.card ι + (if Odd g then 1 else 0) := by
  classical
  rw [words,stable,ite_eq_left he,top_inf_eq]
  have hn : ((g+1 : ℕ) : F) = 0 ↔ Odd g := by
    rw [ZMod.natCast_eq_zero_iff,← even_iff_two_dvd,Nat.even_iff,Nat.odd_iff]
    omega
  split
  next ho =>
    have hz : parity d = 0 := LinearMap.ext fun x => by
      rw [weight_even d h he,hn.mpr ho,zero_mul]; rfl
    rw [hz,ker_zero,finrank_top,finrank_prod,finrank_pi,finrank_self]
  next ho =>
    have hk : ker (parity d) = ker (LinearMap.snd F (ι → F) F) := by
      ext x
      rw [mem_ker,mem_ker,weight_even d h he,mul_eq_zero]
      rw [hn,or_iff_right ho]; rfl
    have t := (LinearMap.snd F (ι → F) F).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (fun y => ⟨(0,y),rfl⟩),finrank_top,
      finrank_self,finrank_prod,finrank_self,finrank_pi] at t
    rw [hk]
    rw [Nat.add_comm] at t
    exact Nat.add_right_cancel t

def diagonal (d : ι → ℕ) (h : Even (∑ i, d i)) : Submodule F (words d) :=
  F ∙ (⟨base ι, constant d h⟩ : words d)

def width (d : ι → ℕ) (h : Even (∑ i, d i)) : ℕ :=
  finrank F (words d ⧸ diagonal d h)

theorem quotient [Nonempty ι] (d : ι → ℕ) (h : Even (∑ i, d i)) :
    width d h + 1 = finrank F (words d) := by
  have ne : (⟨base ι, constant d h⟩ : words d) ≠ 0 := by
    intro e
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact one_ne_zero (congrArg (fun x : words d => x.val.1 i) e : (1:F) = 0)
  have t := (diagonal d h).finrank_quotient_add_finrank
  rw [show finrank F (diagonal d h) = 1 from finrank_span_singleton ne] at t
  exact t

theorem even_degree [Nonempty ι] (d : ι → ℕ) {g : ℕ} (h : ∑ i, d i = 2*g+2)
    (hv : Even (∑ i, d i)) :
    ((∀ i, Even (d i)) → width d hv + 1 = Fintype.card ι + (if Odd g then 1 else 0)) ∧
    ((¬ ∀ i, Even (d i)) → width d hv + 2 = Fintype.card ι) := by
  have q := quotient d hv
  exact ⟨fun he => q.trans (free d h he),fun hn => by have := rigid d hn; omega⟩

/-- The extra singleton is the point at infinity. -/
theorem odd_degree (d : ι → ℕ) (hv : Even (∑ i, (Option.elim i 1 d))) :
    width (fun i => Option.elim i 1 d) hv + 1 = Fintype.card ι := by
  have h := rigid (fun i => Option.elim i 1 d) (fun e => by simpa using e none)
  rw [Fintype.card_option] at h
  rw [quotient]
  omega

end
end NonSplitAllGenusTwist.Cycles
