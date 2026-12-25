import TwistCompatibility.Genus2.Local.TreeCheck
import TwistCompatibility.Genus2.Family.Kummer
import TwistCompatibility.Genus2.Family.PencilBlocks

noncomputable section
namespace TwistCompatibility.Genus2.Local.Trees
open Curves Module Submodule
local notation "𝔹" => ZMod 2

/-- The affine check works also for three roots with two powers of
the denominator absorbed into the ordinate. -/
theorem cubic_point {p : ℕ} [Fact p.Prime] {E : Curve} {d : ℤ} {w : Point}
    (h3 : E.roots.length = 3) (hw : pointOK E p d w = true) : OnCurve ℚ_[p] E d w := by
  obtain ⟨hd,y,hy⟩ := affine_square hw
  have hn : (w.den : ℚ_[p]) ≠ 0 := by exact_mod_cast hd
  have aux (l : List ℤ) :
      (((l.map fun a => w.num - w.den*a).prod : ℤ) : ℚ_[p]) =
        (w.den : ℚ_[p])^l.length *
          (l.map fun (a : ℤ) => (w.num : ℚ_[p])/w.den - (a : ℚ_[p])).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,Int.cast_mul,ih,
        Int.cast_sub,pow_succ]
      field_simp
  refine ⟨hd,y / (w.den : ℚ_[p])^2,?_⟩
  rw [div_pow,hy,rhs,Int.cast_mul,aux,h3]
  push_cast
  field_simp

def Points (n p : ℕ) [Fact p.Prime] (E : Curve) (d : ℤ) (w : Sample) : Prop :=
  (∀ x ∈ w.pts, SquareClass.Witness ℚ_[p] E (w.chart p d) x) ∧
  w.pts.map (fun x => compress n (classes E p d x)) = w.rows ∧
  (∀ x ∈ w.rows, x < 2^(2*n)) ∧ finrank 𝔹 (rowSpace (2*n) w.rows) = n

theorem actual {n p : ℕ} [Fact p.Prime] {E : Curve} {d : ℤ} {w : Sample}
    (hn : n = 2 ∨ n = 4) (hw : check n p E d w = true) : Points n p E d w := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,bounded_spec,List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨hN,_⟩,hb⟩,hr⟩,hs⟩,hp⟩,he⟩ := hw
  refine ⟨fun x hx => SquareClass.witness (.inr (Fact.out : Nat.Prime p)) hs hx ?_,he,hb,
    (rank_span _ _ hb).symm.trans hr⟩
  rcases hn with rfl|rfl
  · exact cubic_point hN (hp x hx)
  · have h := affine_square (hp x hx)
    exact cleared hN h.1 h.2

theorem union_space (n : ℕ) (l m : List ℕ) :
    rowSpace n (l ++ m) = rowSpace n l ⊔ rowSpace n m := by
  apply le_antisymm
  · rw [rowSpace_le]
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact mem_sup_left (row_mem h)
    · exact mem_sup_right (row_mem h)
  exact sup_le (rowSpace_le.mpr fun _ h => row_mem (List.mem_append_left _ h))
    (rowSpace_le.mpr fun _ h => row_mem (List.mem_append_right _ h))

def Test.L (w : Test) (z : Bool) :=
  rowSpace 8 (if z then w.last else w.first).curve.rows

theorem frames {w : Test} (hh : w.ok = true) :
    frameCheck w.shape 1 w.first = true ∧ frameCheck w.shape w.ns w.last = true := by
  simp only [Test.ok,Bool.and_eq_true] at hh
  exact ⟨hh.1.1.1.2,hh.1.1.2⟩

theorem intersection {w : Test} [Fact w.shape.p.Prime] (hh : w.ok = true) :
    finrank 𝔹 (w.L false ⊓ w.L true : Submodule 𝔹 _) = 4 - w.shape.r ∧ w.shape.r ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := frames hh
  simp only [frameCheck,Bool.and_eq_true] at h₁ h₂
  have ha := actual (.inr rfl) h₁.1.1
  have hb := actual (.inr rfl) h₂.1.1
  have hv : ∀ x ∈ w.first.curve.rows ++ w.last.curve.rows, x < 2^8 := by
    intro x hx
    exact (List.mem_append.mp hx).elim (ha.2.2.1 x) (hb.2.2.1 x)
  simp only [Test.ok,Bool.and_eq_true,beq_iff_eq] at hh
  have h := hh.1.2
  rw [rank_span _ _ hv,union_space] at h
  have ht := finrank_sup_add_finrank_inf_eq (w.L false) (w.L true)
  have hr : finrank 𝔹 (w.L false ⊔ w.L true : Submodule 𝔹 _) = 4+w.shape.r := h
  rw [hr,show finrank 𝔹 (w.L false) = 4 from ha.2.2.2,
    show finrank 𝔹 (w.L true) = 4 from hb.2.2.2] at ht
  omega

theorem graph_ends {w : Test} (h : w.ok = true) (hr : w.shape.r = 4) :
    w.L false = rowSpace 8 (graph w.base) ∧
    w.L true = rowSpace 8 (graph (w.base.zipWith (· ^^^ ·) w.change)) ∧
    w.change.map (lin w.change) = [1,2,4,8] := by
  simp only [Test.ok,Bool.and_eq_true] at h
  have he := h.2
  simp only [hr,bne_self_eq_false,Bool.false_or,graphCheck,Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨(Pencil.matching he.1.1.1).symm,(Pencil.matching he.1.1.2).symm,he.1.2⟩

end TwistCompatibility.Genus2.Local.Trees
