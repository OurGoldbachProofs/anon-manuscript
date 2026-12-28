import CernySynchronizingAndSpectralDescentSystems.CsaWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

def twinA (i : Fin 5) : Fin 5 :=
  if i = 0 then 1 else if i = 2 then 3 else if i = 3 then 2 else 0

def twinF (i : Fin 5) : Fin 5 :=
  if i = 4 then 4 else if i = 1 ∨ i = 3 then 2 else 0

def twinDFA : DFA (Fin 5) Bool := ⟨fun b => if b then twinF else twinA⟩

theorem twin_reset : Resets twinDFA [false,true,true] := ⟨0,by decide⟩

theorem twin_cycles :
    (∀ x, twinA x ≠ x) ∧ (∀ x, twinA (twinA x) = x ↔ x ≠ 4) ∧ twinA 4 = 0 := by
  decide

def beltT (v : Fin 5 → ℚ) (i : Fin 5) : ℚ :=
  if i = 0 then v 1+v 4 else if i = 1 then v 0 else if i = 2 then v 3
  else if i = 3 then v 2 else 0

def beltF (v : Fin 5 → ℚ) (i : Fin 5) : ℚ :=
  if i = 0 then v 0+v 2 else if i = 2 then v 1+v 3 else if i = 4 then v 4 else 0

def beltC (i : Fin 5) : ℚ := if i = 4 then 0 else 1

def beltU := beltF beltC - beltC

def twinTerm (i j : ℕ) := beltT^[j+1] (beltF (beltT^[i] beltU))

def twinOmega := ∑ j ∈ Finset.range 4, ∑ i ∈ Finset.range (4-j), twinTerm i j

theorem twin_actions (v : Fin 5 → ℚ) (y : Fin 5) :
    (∑ x, if twinA x = y then v x else 0) = beltT v y ∧
    (∑ x, if twinF x = y then v x else 0) = beltF v y := by
  fin_cases y <;> simp [Fin.sum_univ_succ, twinA, twinF, beltT, beltF]

theorem belt_antisymmetric : beltT beltU = -beltU := by
  funext i
  fin_cases i <;> norm_num [beltT,beltU,beltF,beltC]

theorem belt_negative (v : Fin 5 → ℚ) : beltT (-v) = -beltT v := by
  funext i
  fin_cases i <;> simp [beltT, add_comm]

theorem belt_period (k : ℕ) : beltT^[k+2] beltU = beltT^[k] beltU := by
  rw [Function.iterate_add_apply]
  have ht : beltT^[2] beltU = beltU := by
    change beltT (beltT beltU) = _
    rw [belt_antisymmetric,belt_negative,belt_antisymmetric,neg_neg]
  rw [ht]

theorem belt_base_zero : ∑ i ∈ Finset.range 4, beltT^[i+1] beltU = 0 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,belt_period,
    Function.iterate_zero_apply,Function.iterate_one,belt_antisymmetric]
  abel

theorem belt_constraint (i : ℕ) :
    (beltT^[i] beltU) 0 = (beltT^[i] beltU) 2 ∧
    (beltT^[i] beltU) 1 = (beltT^[i] beltU) 3 ∧ (beltT^[i] beltU) 4 = 0 := by
  induction i with
  | zero => norm_num [beltU,beltF,beltC]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp [beltT,ih]

set_option maxHeartbeats 800000 in
theorem belt_escape :
    twinOmega ∉ Submodule.span ℚ (Set.range (fun i : ℕ => beltT^[i+1] beltU)) := by
  have hc (v : Fin 5 → ℚ)
      (hv : v ∈ Submodule.span ℚ (Set.range (fun i : ℕ => beltT^[i+1] beltU))) :
      v 0 = v 2 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact (belt_constraint (i+1)).1
    | zero => rfl
    | add x y _ _ ih jh => simp only [Pi.add_apply, ih, jh]
    | smul c x _ ih => simp only [Pi.smul_apply, ih]
  intro h
  have he := hc _ h
  norm_num [twinOmega, Finset.sum_range_succ, twinTerm, Function.iterate_succ_apply',
    beltT,beltF,beltU,beltC] at he

end CernySynchronizingAndSpectralDescentSystems
