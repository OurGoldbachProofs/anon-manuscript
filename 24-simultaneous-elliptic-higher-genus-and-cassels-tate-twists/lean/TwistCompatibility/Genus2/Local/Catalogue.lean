import TwistCompatibility.Genus2.Local.TreeImages
import TwistCompatibility.Genus2.Local.Representatives3
import TwistCompatibility.Genus2.Local.Representatives5
import TwistCompatibility.Genus2.Local.Representatives7
import TwistCompatibility.Genus2.Local.Representatives11
import TwistCompatibility.Genus2.Local.Representatives13

noncomputable section
namespace TwistCompatibility.Genus2.Local.Trees
open Curves Module
local notation "𝔹" => ZMod 2

def tests := tests3 ++ tests5 ++ tests7 ++ tests11 ++ tests13
def shapes := [3,5,7,11,13].flatMap suite

theorem complete : tests.map Test.shape = shapes := by
  rw [tests,List.map_append,List.map_append,List.map_append,List.map_append,
    coverage3,coverage5,coverage7,coverage11,coverage13]
  simp [shapes,List.append_assoc]

theorem checked : tests.all Test.ok = true := by
  simp only [tests,List.all_append,all3,all5,all7,all11,all13,Bool.and_self]

def oriented (l : List Shape) := l.flatMap fun s => [(s,false),(s,true)]

theorem census :
    (oriented (tests.map Test.shape)).length = 648 ∧
    (List.range 5).map (fun r =>
      (oriented (tests.map Test.shape)).countP (fun w => w.1.r == r)) =
      [18,56,220,120,234] := by
  rw [complete]
  decide +kernel

theorem tested_primes {s : Shape} (h : s ∈ shapes) : s.p.Prime := by
  have hall : shapes.all (fun x => [3,5,7,11,13].contains x.p) = true := by decide +kernel
  have hh := List.all_eq_true.mp hall s h
  simp at hh
  rcases hh with h|h|h|h|h <;> rw [h] <;> decide

def Test.endpt (w : Test) (z : Bool) := if z then w.last else w.first
def Test.twist (w : Test) (z : Bool) := if z then w.ns else 1

theorem result {w : Test} [Fact w.shape.p.Prime] (hw : w.ok = true) (z : Bool) :
    let s := w.shape
    let f := w.endpt z
    let d := w.twist z
    Points 4 s.p s.model d f.curve ∧
    (s.l ≠ 0 → Points 2 s.p s.left d f.a ∧ Points 2 s.p s.right d f.b ∧
      f.curve.image8 = Edge.together f.a.image4 f.b.image4) ∧
    finrank 𝔹 (w.L z ⊓ w.L (!z) : Submodule 𝔹 _) + s.r = 4 := by
  have hf : frameCheck w.shape (w.twist z) (w.endpt z) = true := by
    cases z
    · exact (frames hw).1
    · exact (frames hw).2
  have hu := hf
  simp only [frameCheck,Bool.and_eq_true] at hu
  refine ⟨actual (.inr rfl) hu.1.1,direct hf,?_⟩
  have hl := (intersection hw)
  have hr := (hl.1 ▸ Nat.sub_add_cancel hl.2 :
    finrank 𝔹 (w.L false ⊓ w.L true : Submodule 𝔹 _) + w.shape.r = 4)
  cases z
  · exact hr
  · rw [Bool.not_true,inf_comm]; exact hr

theorem realized (s : Shape) (hs : s ∈ shapes) :
    ∃ w : Test, w.shape = s ∧ w.ok = true := by
  rw [← complete] at hs
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact ⟨w,rfl,List.all_eq_true.mp checked w hw⟩

theorem edge_three (a : List ℤ) (d : ℤ)
    (h : (a = [0,7,14,1,8] ∧ d = 1) ∨ (a = [0,7,56,1,8] ∧ (d = 1 ∨ d = 7))) :
    ∃ w : Test, w.shape.model.roots = a ∧ w.shape.model.lead = d ∧
      w.shape.p = 7 ∧ w.ok = true ∧ w.shape.r = 3 ∧
      finrank 𝔹 (w.L false ⊓ w.L true : Submodule 𝔹 _) = 1 := by
  have he : ∃ s ∈ shapes, s.model.roots = a ∧ s.model.lead = d ∧ s.p = 7 ∧ s.r = 3 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact ⟨⟨7,1,[0,1],0⟩,by decide +kernel⟩
    · exact ⟨⟨7,1,[1,1],0⟩,by decide +kernel⟩
    · exact ⟨⟨7,1,[1,1],1⟩,by decide +kernel⟩
  obtain ⟨s,hs,ha,hd,hp,hr⟩ := he
  obtain ⟨w,rfl,hw⟩ := realized s hs
  let : Fact w.shape.p.Prime := ⟨tested_primes hs⟩
  exact ⟨w,ha,hd,hp,hw,hr,(intersection hw).1.trans (by rw [hr])⟩

end TwistCompatibility.Genus2.Local.Trees
