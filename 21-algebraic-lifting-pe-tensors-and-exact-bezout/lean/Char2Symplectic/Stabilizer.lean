import Char2Symplectic.Transfer.AllGraphs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Stabilizer
open Universal.Graph Transfer.Restricted
abbrev F := ZMod 2
variable {k : ℕ}

structure Pauli (k : ℕ) where
  X : Fin k → V F
  Z : Fin k → V F

def commutation (p q : Pauli k) : F := ∑ i, (p.X i ⬝ᵥ q.Z i + p.Z i ⬝ᵥ q.X i)

/-- Two individual axes in each pair. Both are X for 0 and Y for 1. -/
def paired (b : Fin k → F) (p : Pauli k) (i : Fin k) : V F :=
  p.Z i + b i • p.X i

def axis (b : Fin k → F) (i : Fin k) (j : Fin 2) : Pauli k :=
  ⟨Pi.single i (Pi.single j 1),Pi.single i (Pi.single j (b i))⟩

theorem axisSyndrome (b : Fin k → F) (p : Pauli k) (i : Fin k) (j : Fin 2) :
    commutation p (axis b i j) = paired b p i j := by
  rw [commutation,Finset.sum_eq_single i]
  · simp [axis,paired,add_comm,mul_comm]
  · intro a _ ha; simp [axis,ha]
  · simp

variable (D : System F k)

def labels (v : Family F k) : Pauli k :=
  ⟨fun i => D.C i (v i), fun i => (J (K := F)).mulVec
    (D.C i (row (D.W i) v) + (A (D.s i) (D.e i) 0).mulVec (D.C i (v i)))⟩

theorem faithful : Function.Injective (labels D) := by
  intro v w h
  funext i
  exact (D.C i).injective (congrArg (fun p => p.X i) h)

theorem commutes (v w : D.L) : commutation (labels D v) (labels D w) = 0 := by
  refine Eq.trans ?_ (D.iso v v.property w w.property)
  apply Finset.sum_congr rfl
  intro i _
  simp [labels,pairing,pair,Matrix.vecHead,Matrix.vecTail,dotProduct,Fin.sum_univ_two,J,A]
  grind

def checkMap (b : Fin k → F) : D.L →ₗ[F] Family F k where
  toFun v := paired b (labels D v)
  map_add' v w := by
    funext i
    have h : row (D.W i) (v.val + w.val) = row (D.W i) v.val + row (D.W i) w.val := by
      simpa using row_linear (D.W i) v.val w.val 1 1
    simp only [Submodule.coe_add,paired,labels,h,map_add,Pi.add_apply,Matrix.mulVec_add,smul_add]
    abel
  map_smul' c v := by
    funext i
    simp only [paired,labels,Submodule.coe_smul,Data.row_smul,map_smul,Pi.smul_apply,
      Matrix.mulVec_smul,← smul_add, RingHom.id_apply]
    rw [smul_comm (b i),smul_add]

theorem localZero (s e t : F) (x y : V F) :
    (J (K := F)).mulVec (y + (A s e 0).mulVec x) + t • x = 0 ↔
      y = (A s e t).mulVec x := by
  have h : t ^ 2 = t := by revert t; decide
  simp only [funext_iff,Fin.forall_fin_two,Pi.add_apply,Pi.smul_apply,Pi.zero_apply]
  simp [J,A,Matrix.vecHead,Matrix.vecTail,dotProduct,Fin.sum_univ_two,h]
  grind

theorem pairedFullRank (hc : ∀ i a b, pair (D.C i a) (D.C i b) = pair a b) :
    ∃ b, Function.Injective (checkMap D b) ∧
      Module.finrank F (LinearMap.range (checkMap D b)) = Module.finrank F D.L := by
  obtain ⟨b,hb⟩ := universalBinary D hc
  have hi : Function.Injective (checkMap D b) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    refine hb v v.property (fun i => ?_)
    exact (localZero _ _ _ _ _).mp (congrFun hv i)
  exact ⟨b,hi,LinearMap.finrank_range_of_inj hi⟩

end Char2Symplectic.Stabilizer
