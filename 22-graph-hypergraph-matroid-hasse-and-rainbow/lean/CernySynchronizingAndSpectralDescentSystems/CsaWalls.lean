import CernySynchronizingAndSpectralDescentSystems.CsaAscent
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

def splitA (x : Fin 3) : Fin 3 := if x = 2 then 2 else 0

def splitF (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 2

def splitG (x : Fin 3) : Fin 3 := if x = 1 then 2 else if x = 2 then 1 else 0

def splitDFA : DFA (Fin 3) (Fin 3) :=
  ⟨fun i => if i = 0 then splitA else if i = 1 then splitF else splitG⟩

theorem split_reset : Resets splitDFA [0,2,0] := by
  exact ⟨0, by decide⟩

theorem split_level :
    (∀ x, splitA (splitA x) = splitA x) ∧
    (∀ x, splitA x = x ↔ x = 0 ∨ x = 2) ∧ splitA 1 ≠ 1 := by decide

theorem least_positive_level {Q : Type} [Fintype Q] (a : Q → Q) (x y z : Q)
    (hx : a x = x) (hy : a y = y) (hne : x ≠ y) (hz : a z ≠ z) :
    3 ≤ Fintype.card Q := by
  classical
  have hxz : x ≠ z := by rintro rfl; exact hz hx
  have hyz : y ≠ z := by rintro rfl; exact hz hy
  simpa [hne,hxz,hyz] using Finset.card_le_univ ({x,y,z} : Finset Q)

variable {K : Type} [Field K]

def pushThree (f : Fin 3 → Fin 3) (v : Fin 3 → K) (y : Fin 3) : K :=
  (if f 0 = y then v 0 else 0) + (if f 1 = y then v 1 else 0) +
    (if f 2 = y then v 2 else 0)

def recurrent (K : Type) [Field K] (x : Fin 3) : K := if x = 1 then 0 else 1

def defectThree (K : Type) [Field K] (f : Fin 3 → Fin 3) :=
  pushThree f (recurrent K) - recurrent K

def sumThree (v : Fin 3 → K) :=
  pushThree splitA (pushThree splitG v) +
  pushThree splitA (pushThree splitA (pushThree splitG v)) +
  pushThree splitA (pushThree splitG (pushThree splitA v))

theorem base_vanish (K : Type) [Field K] :
    pushThree splitA (defectThree K splitF) = 0 := by
  funext i
  fin_cases i <;> simp [pushThree,defectThree,splitA,splitF,recurrent]

theorem order_one_wall (K : Type) [Field K] [CharZero K] :
    sumThree (defectThree K splitF) ∉
      Submodule.span K (Set.range (fun i : ℕ =>
        (pushThree splitA)^[i+1] (defectThree K splitF))) := by
  have hz (i : ℕ) : (pushThree splitA)^[i+1] (defectThree K splitF) = 0 := by
    induction i with
    | zero => exact base_vanish K
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      simp [pushThree]
  have htwo : sumThree (defectThree K splitF) 2 = 2 := by
    simp [sumThree,pushThree,splitA,splitG,splitF,recurrent,defectThree,one_add_one_eq_two]
  intro h
  have hs : Submodule.span K (Set.range (fun i : ℕ =>
      (pushThree splitA)^[i+1] (defectThree K splitF))) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have he : sumThree (defectThree K splitF) = 0 := hs h
  rw [he, Pi.zero_apply] at htwo
  exact two_ne_zero htwo.symm

theorem fixed_mode_wall (K : Type) [Field K] [CharZero K] :
    let v := defectThree K splitG
    pushThree splitA v + pushThree splitA (pushThree splitA v) ≠ 0 := by
  intro v h
  have eq := congrFun h 0
  simp [v,pushThree,defectThree,recurrent,splitA,splitG,one_add_one_eq_two] at eq

def cosetSix (K : Type) [Field K] (g x : Fin 6) : K :=
  if (g + x).val % 2 = 0 then 1 else 0

theorem coset_size :
    (Finset.univ.filter (fun x : Fin 6 => x.val % 2 = 0)).card = 3 ∧ 3 % 2 = 1 := by
  decide

theorem coset_span_wall (K : Type) [Field K] :
    Submodule.span K (Set.range (cosetSix K)) ≠ ⊤ := by
  have eq (f : Fin 6 → K) (hf : f ∈ Submodule.span K (Set.range (cosetSix K))) :
      f 0 = f 2 := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      have ht : ∀ i : Fin 6, (i+0).val % 2 = (i+2).val % 2 := by decide
      unfold cosetSix
      rw [ht]
    | zero => rfl
    | add x y _ _ ih jh => simp only [Pi.add_apply, ih, jh]
    | smul c x _ ih => simp only [Pi.smul_apply, ih]
  intro h
  have he := eq (fun x => if x = 0 then 1 else 0) (by rw [h]; exact Submodule.mem_top)
  simp at he

end CernySynchronizingAndSpectralDescentSystems
