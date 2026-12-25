import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.PosOneInThreeSat
open Matrix Equiv

variable {m c : ℕ}

structure Formula (m c : ℕ) where
  clauses : Fin c → Fin m × Fin m × Fin m

def One (x y z : Bool) : Prop :=
  (x = true ∧ y = false ∧ z = false) ∨ (x = false ∧ y = true ∧ z = false) ∨
  (x = false ∧ y = false ∧ z = true)

def Satisfies (φ : Formula m c) (b : Fin m → Bool) : Prop :=
  ∀ j, One (b (φ.clauses j).1) (b (φ.clauses j).2.1) (b (φ.clauses j).2.2)

def Satisfiable (φ : Formula m c) : Prop := ∃ b, Satisfies φ b

abbrev V (c : ℕ) := Fin 3 × Fin c

def var (φ : Formula m c) (i : V c) : Fin m :=
  ![(φ.clauses i.2).1, (φ.clauses i.2).2.1, (φ.clauses i.2).2.2] i.1

def fiber (φ : Formula m c) (a : Fin m) := Finset.univ.filter fun i => var φ i = a

theorem memFiber (φ : Formula m c) (a : Fin m) (i : V c) :
    i ∈ fiber φ a ↔ var φ i = a := by simp [fiber]

def localStep (φ : Formula m c) (a : Fin m) : Perm (V c) :=
  (fiber φ a).exists_cycleOn.choose

theorem orbit (φ : Formula m c) (a : Fin m) :
    (localStep φ a).IsCycleOn (fiber φ a) :=
  (fiber φ a).exists_cycleOn.choose_spec.1

theorem varLocal (φ : Formula m c) (a : Fin m) {i : V c} (h : var φ i = a) :
    var φ (localStep φ a i) = a :=
  (memFiber _ _ _).mp ((orbit φ a).1.1 ((memFiber _ _ _).mpr h))

def step (φ : Formula m c) : Perm (V c) :=
  Equiv.ofBijective (fun i => localStep φ (var φ i) i) <| Finite.injective_iff_bijective.mp <| by
    intro i j h
    have e := (varLocal φ (var φ i) (i := i) rfl).symm.trans
      ((congrArg (var φ) h).trans (varLocal φ (var φ j) (i := j) rfl))
    change localStep φ (var φ i) i = localStep φ (var φ j) j at h
    rw [e] at h
    exact (localStep φ _).injective h

theorem stepApply (φ : Formula m c) (i : V c) : step φ i = localStep φ (var φ i) i := rfl

theorem varStep (φ : Formula m c) (i : V c) : var φ (step φ i) = var φ i :=
  by rw [stepApply]; exact varLocal φ (var φ i) (i := i) rfl

def Consistent (φ : Formula m c) (b : V c → Bool) : Prop :=
  ∀ i, b i = true → b (step φ i) = true

theorem propagate (φ : Formula m c) {b : V c → Bool} (h : Consistent φ b)
    {i j : V c} (he : var φ i = var φ j) (hi : b i = true) : b j = true := by
  let a := var φ j
  obtain ⟨n,_,hn⟩ := (orbit φ a).exists_pow_eq ((memFiber _ _ _).mpr he)
    ((memFiber _ _ _).mpr rfl)
  suffices ∀ t : ℕ, var φ ((localStep φ a ^ t) i) = a ∧
      b ((localStep φ a ^ t) i) = true by
    simpa only [hn] using (this n).2
  intro t
  induction t with
  | zero => exact ⟨he,hi⟩
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply]
    refine ⟨varLocal φ a (i := (localStep φ a ^ t) i) ih.1, ?_⟩
    have hb := h _ ih.2
    rwa [stepApply, ih.1] at hb

def Valid (b : V c → Bool) : Prop :=
  ∀ j, One (b (0,j)) (b (1,j)) (b (2,j))

theorem occurrences (φ : Formula m c) :
    (∃ b, Valid b ∧ Consistent φ b) ↔ Satisfiable φ := by
  classical
  constructor
  · rintro ⟨b,hb,h⟩
    let u (a : Fin m) : Bool := decide (∃ i, var φ i = a ∧ b i = true)
    have hu (i : V c) : u (var φ i) = b i := by
      apply Bool.eq_iff_iff.mpr
      simp only [u,decide_eq_true_eq]
      exact ⟨fun ⟨_,he,hi⟩ => propagate φ h he hi, fun hi => ⟨i,rfl,hi⟩⟩
    refine ⟨u, fun j => ?_⟩
    change One (u (var φ (0,j))) (u (var φ (1,j))) (u (var φ (2,j)))
    rw [hu,hu,hu]
    exact hb j
  · rintro ⟨u,hu⟩
    refine ⟨fun i => u (var φ i), fun j => hu j, ?_⟩
    intro i hi
    change u (var φ (step φ i)) = true
    rwa [varStep]

variable {F : Type} [Field F]

def bit (F : Type) [Field F] (b : Bool) : F := if b then 1 else 0

def clause (x y z : F) : Matrix (Fin 4) (Fin 4) F :=
  !![3, 1, 1, 1; 1, 1-x, 0, 0; 1, 0, 1-y, 0; 1, 0, 0, 1-z]

theorem clauseDet (x y z : F) :
    (clause x y z).det = 3*(1-x)*(1-y)*(1-z) -
      (1-x)*(1-y) - (1-y)*(1-z) - (1-x)*(1-z) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, clause]
  ring

theorem clauseTruth (F : Type) [Field F] (a b d : Bool) :
    (clause (bit F a) (bit F b) (bit F d)).det ≠ 0 ↔ One a b d := by
  rw [clauseDet]
  cases a <;> cases b <;> cases d <;> norm_num [One,bit]

def arrow (x y : F) : Matrix (Fin 2) (Fin 2) F := !![x,1;1,1-y]

theorem arrowTruth (F : Type) [Field F] (a b : Bool) :
    (arrow (bit F a) (bit F b)).det ≠ 0 ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [arrow,det_fin_two,bit]

end Char2Symplectic.PosOneInThreeSat
