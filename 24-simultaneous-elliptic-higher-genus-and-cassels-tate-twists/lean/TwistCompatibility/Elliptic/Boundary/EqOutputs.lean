import TwistCompatibility.Elliptic.Boundary.EqPivot

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Module
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {a b n m g l : ℕ}

structure Coordinates (K : Type) [Field K] (n b m g l : ℕ) where
  e : Fin l ⊕ Fin m ≃ Fin b
  Y : Matrix (Fin g) (Fin n) K
  independent : LinearIndependent K Y.row
  L : Matrix (Fin l) (Fin n) K
  S : Matrix (Fin l) (Fin m) K

namespace Coordinates

variable (C : Coordinates K n b m g l)

def piv (u : Col K b) : Col K l := u ∘ C.e ∘ Sum.inl

def free (u : Col K b) : Col K m := u ∘ C.e ∘ Sum.inr

def lift (x : Col K n) (u : Col K m) (c : Col K l) : Col K b :=
  Sum.elim (C.L *ᵥ x + C.S *ᵥ u + c) u ∘ C.e.symm

theorem lift_free (x : Col K n) (u : Col K m) (c : Col K l) : C.free (C.lift x u c) = u := by
  ext i
  simp [free,lift]

theorem lift_piv (x : Col K n) (u : Col K m) (c : Col K l) :
    C.piv (C.lift x u c) = C.L *ᵥ x + C.S *ᵥ u + c := by
  ext i
  simp [piv,lift]

theorem recover {x : Col K n} {u : Col K b} {c : Col K l}
    (h : C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + c) :
    C.lift x (C.free u) c = u := by
  funext i
  obtain ⟨j|j,rfl⟩ := C.e.surjective i
  · exact congrFun ((C.lift_piv x (C.free u) c).trans h.symm) j
  · exact congrFun (C.lift_free x (C.free u) c) j

end Coordinates

theorem row_reduction (T : Matrix (Fin a) (Fin n) K) :
    ∃ Y : Matrix (Fin T.rank) (Fin n) K, LinearIndependent K Y.row ∧
      ∀ x y, Y *ᵥ x = Y *ᵥ y ↔ T *ᵥ x = T *ᵥ y := by
  obtain ⟨m,e,hi,hp⟩ := column_split Tᵀ
  rw [← rank_transpose]
  let Y := T.submatrix (e ∘ Sum.inl) id
  refine ⟨Y,mulVec_injective_iff.mp hi,fun x y => ⟨?_,fun h => funext fun i =>
    congrFun h (e (.inl i))⟩⟩
  intro h
  funext j
  rw [range_mulVecLin,range_mulVecLin] at hp
  have hj : T.row j ∈ Submodule.span K (Set.range Y.row) := by
    change Tᵀ.col j ∈ Submodule.span K (Set.range (Tᵀ.submatrix id (e ∘ Sum.inl)).col)
    rw [hp]
    exact Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hj
  change T.row j ⬝ᵥ x = T.row j ⬝ᵥ y
  rw [← hv,sum_dotProduct,sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct,smul_dotProduct]
  exact congrArg (v i • ·) (congrFun h i)

theorem output_rank (U : Matrix (Fin a) (Fin n) K) (V : Matrix (Fin a) (Fin b) K) :
    ∃ (m g : ℕ) (C : Coordinates K n b m g V.rank),
      b = m + V.rank ∧ (fromCols U V).rank = g + V.rank ∧
      ∀ (c : Col K a), (∃ x u, U *ᵥ x + V *ᵥ u = c) →
      ∃ (d : Col K g) (f : Col K V.rank), ∀ (x : Col K n) (u : Col K b),
        U *ᵥ x + V *ᵥ u = c ↔ C.Y *ᵥ x = d ∧
          C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + f := by
  obtain ⟨m,e,hi,hp⟩ := column_split V
  let P := V.submatrix id (e ∘ Sum.inl)
  let Q := V.submatrix id (e ∘ Sum.inr)
  obtain ⟨R,hr⟩ := projection P hi
  let T := U - P * (R * U)
  obtain ⟨Y,hY,hy⟩ := row_reduction T
  let C : Coordinates K n b m T.rank V.rank := ⟨e,Y,hY,-(R*U),-(R*Q)⟩
  refine ⟨m,T.rank,C,?_,residual_rank U V P R hr hp,?_⟩
  · simpa [add_comm] using (Fintype.card_congr e).symm
  intro c hc
  obtain ⟨x₀,u₀,h₀⟩ := hc
  refine ⟨Y *ᵥ x₀,R *ᵥ c,?_⟩
  have hpr (u : Col K b) : P *ᵥ R *ᵥ V *ᵥ u = V *ᵥ u := by
    have h : V *ᵥ u ∈ LinearMap.range P.mulVecLin := by rw [hp]; exact ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := h
    rw [← hv,mulVecLin_apply,hr]
  have res (x : Col K n) (u : Col K b) :
      (U *ᵥ x + V *ᵥ u) - P *ᵥ R *ᵥ (U *ᵥ x + V *ᵥ u) = T *ᵥ x := by
    rw [mulVec_add,mulVec_add,hpr,show T = U - P * (R * U) from rfl,sub_mulVec,
      ← mulVec_mulVec,← mulVec_mulVec]
    abel
  intro x u
  have piv (x : Col K n) (u : Col K b) :
      R *ᵥ (U *ᵥ x + V *ᵥ u) = R *ᵥ c ↔
      C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + R *ᵥ c := by
    have hu : V *ᵥ u = P *ᵥ C.piv u + Q *ᵥ C.free u := split_vector V e u
    rw [hu,mulVec_add,mulVec_add,hr,show C.L = -(R*U) from rfl,
      show C.S = -(R*Q) from rfl,neg_mulVec,neg_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    constructor <;> intro h
    · rw [← h]
      abel
    · rw [h]
      abel
  change _ ↔ Y *ᵥ x = _ ∧ _
  rw [hy,← piv,← res x u,← res x₀ u₀,h₀]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,h'⟩
    rw [h'] at h
    exact sub_left_inj.mp h

end TwistCompatibility.Elliptic.Boundary.EqNine
