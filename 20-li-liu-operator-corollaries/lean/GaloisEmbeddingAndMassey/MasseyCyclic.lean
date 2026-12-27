import GaloisEmbeddingAndMassey.MasseyLow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Cyclic

open Massey Cohomology Dwyer

abbrev K := ZMod 3
abbrev C := Multiplicative K
abbrev D := Multiplicative (ZMod 9)

def a : C1 C K := ⟨Multiplicative.toAdd,IsLocallyConstant.of_discrete _⟩

def b : C1 C K := ⟨fun x => if x.toAdd = 2 then 1 else 0,IsLocallyConstant.of_discrete _⟩

def T : C2 C K := cup a b + cup b a

theorem character : Closed a := (closed_iff a).mpr fun _ _ => rfl

theorem pair : δ b = cup a a := by
  apply LocallyConstant.ext
  rintro ⟨g,h⟩
  exact (by decide : ∀ x y : K, (if x+y=2 then (1:K) else 0) -
    (if x=2 then 1 else 0) - (if y=2 then 1 else 0) = x*y) g.toAdd h.toAdd

def x (i : K) : C := Multiplicative.ofAdd i

def trace (f : C2 C K) := f (x 0,x 1) + f (x 1,x 1) + f (x 2,x 1)

theorem trace_boundary {f : C2 C K} (hf : Exact f) : trace f = 0 := by
  obtain ⟨u,rfl⟩ := hf
  unfold trace
  rw [δ_eval,δ_eval,δ_eval,show x 0 * x 1 = x 1 from rfl,show x 1 * x 1 = x 2 from rfl,
    show x 2 * x 1 = x 0 from rfl]
  have e : (3:K) = 0 := by decide
  linear_combination -u (x 1) * e

theorem trace_T : trace T = 1 := by
  unfold trace T
  simp only [LocallyConstant.add_apply,cup_eval]
  decide

theorem nonzero : ¬ Exact T := fun hf => one_ne_zero (trace_T.symm.trans (trace_boundary hf))

def red : D →* C := MonoidHom.mk' (fun g =>
  Multiplicative.ofAdd (ZMod.castHom (show 3 ∣ 9 by decide) K g.toAdd))
  (fun g h => congrArg Multiplicative.ofAdd
    (map_add (ZMod.castHom (show 3 ∣ 9 by decide) K) g.toAdd h.toAdd))

def carry : C1 D K := ⟨fun g => ↑(g.toAdd.val / 3),IsLocallyConstant.of_discrete _⟩

theorem inflation (g h : D) : δ carry (g,h) = T (red g,red h) := by
  exact (by decide : ∀ i j : ZMod 9,
    (((i+j).val / 3 : ℕ) : K) - (i.val / 3 : ℕ) - (j.val / 3 : ℕ) =
     (i.val : K) * (if (j.val : K) = 2 then 1 else 0) +
      (if (i.val : K) = 2 then 1 else 0) * (j.val : K)) g.toAdd h.toAdd

theorem triple_nonzero : 0 ∉ product (assemble (tripleArray a a a b b)) := by
  rw [triple_zero_iff character character character pair pair]
  rintro ⟨u,v,hu,_,e⟩
  have z := trace_boundary e
  have t := trace_T
  unfold trace T at *
  simp only [LocallyConstant.add_apply, cup_eval] at t z
  have U := (closed_iff _).mp hu
  have U0 := U (x 0) (x 1)
  have U2 := U (x 1) (x 1)
  rw [show x 0 * x 1 = x 1 from rfl] at U0
  rw [show x 1 * x 1 = x 2 from rfl] at U2
  have k : a (x 0) + a (x 1) + a (x 2) = 0 := by decide
  have e3 : (3:K) = 0 := by decide
  apply (one_ne_zero : (1:K) ≠ 0)
  linear_combination z - t - v (x 1) * k + a (x 1) * U0 - a (x 1) * U2 - a (x 1)*u (x 1)*e3

theorem zero_left (v : C1 C K) : cup 0 v = 0 := by
  apply LocallyConstant.ext
  rintro ⟨g,h⟩
  simp [cup_eval]

theorem zero_right (v : C1 C K) : cup v 0 = 0 := by
  apply LocallyConstant.ext
  rintro ⟨g,h⟩
  simp [cup_eval]

theorem four_nonunique :
    0 ∈ product (assemble (fourArray a 0 0 a 0 0 0 0 0)) ∧
    ∃ v ∈ product (assemble (fourArray a 0 0 a 0 0 0 0 0)), v ≠ 0 := by
  have z : Closed (0 : C1 C K) := map_zero δ
  have u : δ 0 = cup a (0 : C1 C K) := by rw [map_zero,zero_right]
  have v : δ 0 = cup (0 : C1 C K) a := by rw [map_zero,zero_left]
  have h := four_valid character z z character u
    (show δ 0 = cup (0 : C1 C K) 0 by rw [map_zero,zero_left]) v
    (show δ 0 = cup a 0 + cup 0 0 by rw [map_zero,zero_left,zero_right,add_zero])
    (show δ 0 = cup 0 0 + cup 0 a by rw [map_zero,zero_left,zero_left,add_zero])
  have k := four_valid character z z character u
    (show δ a = cup 0 0 by rw [character,zero_left]) v
    (show δ b = cup a a + cup 0 0 by rw [pair,zero_left,add_zero])
    (show δ b = cup 0 0 + cup a a by rw [pair,zero_left,zero_add])
  constructor
  · have e : obstruction h = 0 := by
      rw [obstruction_formula,cl_eq_zero,four_value,zero_left,zero_right,zero_left,add_zero,add_zero]
      exact ⟨0,map_zero δ⟩
    exact e ▸ self_mem h
  · refine ⟨obstruction k,⟨_,k,four_edges _ _ _ _ _ _ _ _ _ _ _ _ _ _,rfl⟩,?_⟩
    rw [obstruction_formula,ne_eq,cl_eq_zero,four_value,zero_left,add_zero]
    exact nonzero

end Cyclic
end GaloisEmbeddingAndMassey
