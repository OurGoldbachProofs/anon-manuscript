import TwistCompatibility.Elliptic.Boundary.EqCounting
import TwistCompatibility.Elliptic.Boundary.SchurElimination

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix hiding row
open TwistCompatibility.Upstream.Frequency (Args Col)
open TwistCompatibility.Upstream.Graph (Data V row quadric)
open Ports (Supported Locus Normal offset trunc)
open scoped Classical

variable {K : Type} [Field K] {k n b a : ℕ} {D : Data K k} {S : Finset (Fin k)}

def tests (D : Data K k) (f : Fin k → K) (S : Finset (Fin k)) :
    Matrix (Fin 2) ↥S K := Matrix.of ![trunc S D.e,trunc S f]

structure Order (D : Data K k) (S : Finset (Fin k)) (n b : ℕ) where
  e : Fin n ⊕ Fin b ≃ ↥S
  hi : ∀ i, D.e (e (.inl i)) = 1
  hj : ∀ j, D.e (e (.inr j)) = 0

theorem order_exists (D : Data K k) (S : Finset (Fin k))
    (he : ∀ i, D.e i = 0 ∨ D.e i = 1) :
    ∃ n b, Nonempty (Order D S n b) := by
  let z := fun i : ↥S => D.e i.val ≠ 0
  let e := ((Fintype.equivFin {i // z i}).symm.sumCongr
    (Fintype.equivFin {i // ¬ z i}).symm).trans (Equiv.sumCompl z)
  exact ⟨_,_,⟨e,fun i => (he _).resolve_left ((Fintype.equivFin {i // z i}).symm i).property,
    fun i => not_not.mp ((Fintype.equivFin {i // ¬z i}).symm i).property⟩⟩

namespace Order
variable (L : Order D S n b) (P : Ports K a) (f : Fin k → K) (hn : Normal D) (p : Col K a)

def i (x : Fin n) := (L.e (.inl x)).val
def j (x : Fin b) := (L.e (.inr x)).val
def X (v : Fin k → V K) (c : Fin 2) : Col K n := fun x => v (L.i x) c
def Y (v : Fin k → V K) (c : Fin 2) : Col K b := fun x => v (L.j x) c

def encode (v : Fin k → V K) : Args K n b := (L.X v 0,L.X v 1,L.Y v 0,L.Y v 1)

def decode (z : Args K n b) (i : Fin k) : V K :=
  if h : i ∈ S then
    Sum.elim (fun x => ![z.1 x,z.2.1 x]) (fun y => ![z.2.2.1 y,z.2.2.2 y]) (L.e.symm ⟨i,h⟩)
  else 0

theorem supported (z : Args K n b) : Supported S (L.decode z) := by
  intro i h
  simp [decode,h]

theorem read (z : Args K n b) (x : Fin n ⊕ Fin b) :
    L.decode z (L.e x) =
      Sum.elim (fun i => ![z.1 i,z.2.1 i]) (fun j => ![z.2.2.1 j,z.2.2.2 j]) x := by
  simp [decode,(L.e x).property]

theorem extract (z : Args K n b) : L.encode (L.decode z) = z := by
  ext x <;> simp [encode,X,Y,i,j,read]

theorem reconstruct (v : Fin k → V K) (hv : Supported S v) : L.decode (L.encode v) = v := by
  funext t
  by_cases h : t ∈ S
  · change L.decode _ (⟨t,h⟩ : ↥S) = v (⟨t,h⟩ : ↥S)
    obtain ⟨u,hu⟩ := L.e.surjective ⟨t,h⟩
    rw [← hu,L.read]
    cases u <;> ext c <;> fin_cases c <;> rfl
  · exact (L.supported _ _ h).trans (hv _ h).symm

def problem : Problem K 2 b n k where
  D := D
  upper := L.i
  lower := L.j
  upper_one := L.hi
  lower_zero := L.hj
  lower_diag _ := hn.1 _
  G := D.W.submatrix L.i L.i
  B := D.W.submatrix L.j L.i
  tx x := P.offset D f p (L.i x) 0
  ty x := P.offset D f p (L.i x) 1
  bx y := P.offset D f p (L.j y) 0
  by' y := P.offset D f p (L.j y) 1
  U := (tests D f S).submatrix id (L.e ∘ Sum.inl)
  W := (tests D f S).submatrix id (L.e ∘ Sum.inr)
  cx := ![P.E p 0,P.F p 0]
  cy := ![P.E p 1,P.F p 1]

theorem rank_eq : (L.problem P f hn p).outputRank = (tests D f S).rank := by
  have h : fromCols (L.problem P f hn p).U (L.problem P f hn p).W =
      reindex (Equiv.refl _) L.e.symm (tests D f S) := by
    ext z (x|x) <;> rfl
  rw [Problem.outputRank,h,rank_reindex]

theorem row_eq (u : Fin k → K) {v : Fin k → V K} (hv : Supported S v) (c : Fin 2) :
    row u v c = (u ∘ L.i) ⬝ᵥ L.X v c + (u ∘ L.j) ⬝ᵥ L.Y v c := by
  rw [Ports.restrict_row S _ hv,dotProduct,← Equiv.sum_comp L.e,Fintype.sum_sum_type]
  rfl

theorem output_eq {v : Fin k → V K} (hv : Supported S v) :
    let Q := L.problem P f hn p
    P.output D f p v ↔
      Q.U *ᵥ L.X v 0 + Q.W *ᵥ L.Y v 0 = Q.cx ∧ Q.U *ᵥ L.X v 1 + Q.W *ᵥ L.Y v 1 = Q.cy := by
  let Q := L.problem P f hn p
  have aux (c : Fin 2) :
      Q.U *ᵥ L.X v c + Q.W *ᵥ L.Y v c = ![row D.e v c,row f v c] := by
    rw [L.row_eq _ hv,L.row_eq _ hv]
    ext j
    fin_cases j <;> rfl
  intro _
  rw [aux,aux]
  change _ ↔ ![_,_] = ![P.E p 0,P.F p 0] ∧ ![_,_] = ![P.E p 1,P.F p 1]
  simp only [Ports.output,funext_iff,Fin.forall_fin_two,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

include hn in
theorem lower_input {v : Fin k → V K} (hv : Supported S v) (y : Fin b) (c : Fin 2) :
    P.input D f p v (L.j y) c =
    (D.W.submatrix L.j L.i *ᵥ L.X v c) y + P.offset D f p (L.j y) c := by
  have hz : D.W (L.j y) ∘ L.j = 0 := funext fun z => hn.2 _ _ (L.hj y) (L.hj z)
  rw [Ports.input,add_assoc,Pi.add_apply,L.row_eq _ hv,hz,zero_dotProduct,add_zero]
  rfl

variable [CharP K 2]

theorem upper_input {v : Fin k → V K} (hv : Supported S v) (x : Fin n) (c : Fin 2) :
    P.input D f p v (L.i x) c =
      (D.W.submatrix L.i L.i *ᵥ L.X v c) x +
      ((D.W.submatrix L.j L.i)ᵀ *ᵥ L.Y v c) x + P.offset D f p (L.i x) c := by
  have hz : D.W (L.i x) ∘ L.j = (D.W.submatrix L.j L.i)ᵀ x :=
    funext fun y => (D.zero_symmetric (L.hj y) _).symm
  rw [Ports.input,add_assoc,Pi.add_apply,L.row_eq _ hv,hz]
  rfl

end Order
end TwistCompatibility.Elliptic.Boundary.EqNine
