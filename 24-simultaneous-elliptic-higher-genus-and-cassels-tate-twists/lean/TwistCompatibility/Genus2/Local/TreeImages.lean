import TwistCompatibility.Genus2.Local.TreeSound
import TwistCompatibility.Genus2.Local.Triples

noncomputable section
namespace TwistCompatibility.Genus2.Local.Trees
open Curves Family Module Submodule Edge
local notation "𝔹" => ZMod 2

def unpack8 : (Fin 8 → 𝔹) ≃ₗ[𝔹] Star.H where
  toFun x := (fun i => x (i.natAdd 4), fun i => x (i.castAdd 4))
  invFun x := Fin.append x.2 x.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by intro x; ext i; fin_cases i <;> rfl
  right_inv := by intro x; ext i <;> fin_cases i <;> rfl

def unpack4 : (Fin 4 → 𝔹) ≃ₗ[𝔹] Site where
  toFun x := (fun i => x (i.natAdd 2), fun i => x (i.castAdd 2))
  invFun x := Fin.append x.2 x.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by intro x; ext i; fin_cases i <;> rfl
  right_inv := by intro x; ext i <;> fin_cases i <;> rfl

def side (a : Bool) (x : Star.H) : Site :=
  if a then (splitH x).1 else (splitH x).2

set_option maxHeartbeats 3000000 in
theorem extract (a : Bool) (x : ℕ) (hx : x < 2^8) :
    projectTriple a x < 2^4 ∧
    unpack4 (bits 4 (projectTriple a x)) = side a (unpack8 (bits 8 x)) := by
  have h : ∀ b : Bool, ∀ y : Fin 256, projectTriple b y.val < 2^4 ∧
      ∀ i : Fin 2,
      (unpack4 (bits 4 (projectTriple b y.val))).1 i = (side b (unpack8 (bits 8 y.val))).1 i ∧
      (unpack4 (bits 4 (projectTriple b y.val))).2 i = (side b (unpack8 (bits 8 y.val))).2 i := by
    decide +kernel
  exact ⟨(h a ⟨x,hx⟩).1,Prod.ext (funext fun i => ((h a ⟨x,hx⟩).2 i).1)
    (funext fun i => ((h a ⟨x,hx⟩).2 i).2)⟩

def Sample.image4 (a : Sample) := (rowSpace 4 a.rows).map unpack4.toLinearMap
def Sample.image8 (a : Sample) := (rowSpace 8 a.rows).map unpack8.toLinearMap

theorem projected {u v : Sample} (a : Bool)
    (hu : ∀ x ∈ u.rows, x < 2^8) (hv : ∀ x ∈ v.rows, x < 2^4)
    (hd : finrank 𝔹 (rowSpace 4 v.rows) = 2)
    (hr : rank (v.rows ++ u.rows.map (projectTriple a)) = 2)
    (x : ℕ) (hx : x ∈ u.rows) : side a (unpack8 (bits 8 x)) ∈ v.image4 := by
  have hb : ∀ y ∈ v.rows ++ u.rows.map (projectTriple a), y < 2^4 := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact hv _ h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (extract a z (hu _ hz)).1
  rw [rank_span 4 _ hb] at hr
  have he := eq_of_le_of_finrank_eq
    (show rowSpace 4 v.rows ≤ rowSpace 4 (v.rows ++ u.rows.map (projectTriple a)) from
      rowSpace_le.mpr fun _ h => row_mem (List.mem_append_left _ h)) (hd.trans hr.symm)
  rw [← (extract a x (hu x hx)).2]
  apply mem_map_of_mem
  rw [he]
  exact row_mem (List.mem_append_right _ (List.mem_map_of_mem hx))

theorem direct {s : Shape} [Fact s.p.Prime] {d : ℤ} {f : Frame}
    (h : frameCheck s d f = true) (hl : s.l ≠ 0) :
    Points 2 s.p s.left d f.a ∧ Points 2 s.p s.right d f.b ∧
      f.curve.image8 = together f.a.image4 f.b.image4 := by
  simp only [frameCheck,hl,bne_iff_ne,ne_eq,not_false_eq_true,
    ite_true,splitCheck,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨h₀,_⟩,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have hu := actual (.inr rfl) h₀
  have ha := actual (.inl rfl) h₁
  have hb := actual (.inl rfl) h₂
  refine ⟨ha,hb,eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Sample.image8,map_le_iff_le_comap,rowSpace_le]
    intro x hx
    apply (together_iff _ _ (unpack8 (bits 8 x))).mpr
    exact ⟨projected true hu.2.2.1 ha.2.2.1 ha.2.2.2 h₃ x hx,
      projected false hu.2.2.1 hb.2.2.1 hb.2.2.2 h₄ x hx⟩
  · rw [together_dimension,Sample.image8,Sample.image4,Sample.image4,
      LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq]
    exact hu.2.2.2.trans (congrArg₂ (·+·) ha.2.2.2 hb.2.2.2).symm

end TwistCompatibility.Genus2.Local.Trees
