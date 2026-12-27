import TuzaTriangleTransversal.TttPacking
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V]

abbrev Edge (V : Type) := Sym2 V

def face (a b c : V) : Finset (Edge V) := {s(a,b),s(a,c),s(b,c)}

def Triangle (t : Finset (Edge V)) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = face a b c

def Triangles (F : Family (Edge V)) : Prop := ∀ t ∈ F, Triangle t

noncomputable def faces (G : Finset (Edge V)) : Family (Edge V) := by
  classical
  exact G.powerset.filter Triangle

noncomputable def graphFamily [Fintype V] (G : SimpleGraph V) : Family (Edge V) := by
  classical
  exact faces G.edgeFinset

variable {F H : Family (Edge V)} {t u j G : Finset (Edge V)} {a b c : V}

theorem mem_faces : t ∈ faces G ↔ t ⊆ G ∧ Triangle t := by
  classical
  simp [faces]

theorem mem_graphFamily [Fintype V] {A : SimpleGraph V} :
    t ∈ graphFamily A ↔ ∃ x y z, A.Adj x y ∧ A.Adj x z ∧ A.Adj y z ∧ t = face x y z := by
  classical
  rw [graphFamily, mem_faces]
  constructor
  · rintro ⟨h,x,y,z,_,_,_,rfl⟩
    simpa [face] using (show ∃ x' y' z', A.Adj x' y' ∧ A.Adj x' z' ∧ A.Adj y' z' ∧
      face x y z = face x' y' z' from
      ⟨x,y,z,by simpa using h (show s(x,y) ∈ face x y z by simp [face]),
        by simpa using h (show s(x,z) ∈ face x y z by simp [face]),
        by simpa using h (show s(y,z) ∈ face x y z by simp [face]), rfl⟩)
  · rintro ⟨x,y,z,h₁,h₂,h₃,rfl⟩
    exact ⟨by simp [face,Finset.insert_subset_iff,h₁,h₂,h₃],
      x,y,z,h₁.ne,h₂.ne,h₃.ne,rfl⟩

theorem faces_tri (G : Finset (Edge V)) : Triangles (faces G) :=
  fun _ ht => (mem_faces.mp ht).2

theorem graph_tri [Fintype V] (A : SimpleGraph V) : Triangles (graphFamily A) := by
  classical
  exact faces_tri A.edgeFinset

theorem Triangle.size (ht : Triangle t) : t.card = 3 := by
  obtain ⟨x,y,z,h₁,h₂,h₃,rfl⟩ := ht
  exact Finset.card_eq_three.mpr ⟨s(x,y),s(x,z),s(y,z),by simp; grind,
    by simp; grind,by simp; grind,rfl⟩

theorem Triangles.proper (hf : Triangles F) : Proper F :=
  fun t ht => Finset.card_pos.mp (by rw [(hf t ht).size]; decide)

theorem Triangles.sub (hf : Triangles F) (hs : H ⊆ F) : Triangles H := fun t ht => hf t (hs ht)

theorem Triangles.total (hf : Triangles F) (hp : Packs F) :
    (supp F).card = 3 * F.card := by
  rw [supp, Finset.card_biUnion hp]
  simp [Finset.sum_congr rfl (fun t ht => (hf t ht).size),Nat.mul_comm]

theorem tripleBound (hf : Triangles F) : tau F ≤ 3 * nu F := by
  obtain ⟨P,hs,hp,e⟩ := maximum F
  exact (cover_le (maximum_hits hf.proper hs hp e)).trans_eq
    (((hf.sub hs).total hp).trans (by rw [e]))

theorem mem_face {e : Edge V} :
    e ∈ face a b c ↔ e = s(a,b) ∨ e = s(a,c) ∨ e = s(b,c) := by simp [face]

theorem face_swap (a b c : V) : face b a c = face a b c := by
  ext
  simp only [mem_face,show s(b,a) = s(a,b) from Sym2.eq_swap]
  tauto

theorem face_rotate (a b c : V) : face b c a = face a b c := by
  ext
  simp only [mem_face,show s(b,a) = s(a,b) from Sym2.eq_swap,
    show s(c,a) = s(a,c) from Sym2.eq_swap]
  tauto

theorem orient (ht : Triangle t) (he : s(a,b) ∈ t) :
    ∃ x, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ t = face a b x := by
  obtain ⟨x,y,z,h₁,h₂,h₃,rfl⟩ := ht
  simp only [mem_face,Sym2.eq_iff] at he
  rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨_,h₁,h₂,h₃,rfl⟩
  · exact ⟨_,h₁.symm,h₃,h₂,(face_swap ..).symm⟩
  · exact ⟨_,h₂,h₁,h₃.symm,by rw [face_swap b a y,face_rotate b a y]⟩
  · exact ⟨_,h₂.symm,h₃.symm,h₁,face_rotate ..⟩
  · exact ⟨_,h₃,h₁.symm,h₂.symm,(face_rotate ..).symm⟩
  · exact ⟨_,h₃.symm,h₂.symm,h₁.symm,by rw [face_swap b a x,face_rotate x b a]⟩

theorem book_pair (ht : Triangle t) (hu : Triangle u) (hne : t ≠ u)
    (hm : ¬ Disjoint t u) :
    ∃ C : Finset (Edge V), C.card ≤ 2 ∧ ∀ J, Triangle J → ¬ Disjoint J t →
      ¬ Disjoint J u → ¬ Disjoint J C := by
  obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp hm
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨x,hab,hax,hbx,rfl⟩ := orient ht he
    obtain ⟨y,_,hay,hby,rfl⟩ := orient hu he'
    have hxy : x ≠ y := fun h => hne (by rw [h])
    refine ⟨{s(a,b),s(x,y)},Finset.card_le_two,?_⟩
    rintro J ⟨d,f,g,h₁,h₂,h₃,rfl⟩ h k hd
    obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp k
    have ha : s(a,b) ∉ face d f g := fun h' => Finset.disjoint_left.mp hd h' (by simp)
    have hz : s(x,y) ∉ face d f g := fun h' => Finset.disjoint_left.mp hd h' (by simp)
    rcases mem_face.mp hi' with rfl|rfl|rfl <;>
      rcases mem_face.mp hj' with rfl|rfl|rfl <;>
      simp only [mem_face,Sym2.eq_iff] at hi hj ha hz <;> grind

end TuzaTriangleTransversal
