import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower

open Polynomial Multi
variable {K : Type*} [Field K]

def partialBase (A B : K) (x y z : Option K) :=
  match x with
  | none => A*t y*t z+B*(s y*t z+t y*s z-3*t y*t z)
  | some _ => A*s y*s z+B*t y*t z

def tangent (x : Option K) (v : K) :=
  v=0 → ∃ a, x=some a ∧ Branch a

theorem tangentZero {x y z : Option K} {v A B : K} (h : tangent x v)
    (e : v*partialBase A B x y z=0) : station A B x y z := by
  rcases mul_eq_zero.mp e with r|r
  · obtain ⟨a,rfl,t'⟩ := h r
    exact .inl t'
  cases x
  · exact r
  · exact .inr r

def row (A B C : K) (x y z : Option K) (i j k : K) : Fin 4 → K :=
  ![i*partialBase A B x y z,j*partialBase A B y x z,k*partialBase A B z x y,
    C*Multi.weight x y z]

variable [CharZero K] (b : Block) (L : List ℕ)

def differential (u x y z : Option K) (i j k : K) :=
  match u with
  | none => row 1 0 0 x y z i j k
  | some v => row ((scale b.data L:K)*aeval v (P b.data L)) 1
      ((scale b.data L:K)*aeval v (derivative (P b.data L))) x y z i j k

theorem rowNonzero {u x y z : Option K} {i j k : K}
    (e : member b.data L u x y z)
    (h : tangent x i ∨ ∃ a, x=some a ∧ extra b.data L a)
    (g : tangent y j) (r : tangent z k) : differential b L u x y z i j k ≠ 0 := by
  intro m
  apply smooth b.data L u x y z e
  have f := congrFun m 0
  have n := congrFun m 1
  have l := congrFun m 2
  have p := congrFun m 3
  cases u with
  | none =>
    have y' := tangentZero (A:=1) (B:=0) (y:=x) (z:=z) g n
    have z' := tangentZero (A:=1) (B:=0) (y:=x) (z:=y) r l
    rcases h with a|⟨a,ha,he⟩
    · exact .inl ⟨tangentZero a f,y',z'⟩
    · exact .inr ⟨a,ha,he,y',z'⟩
  | some v =>
    let A := (scale b.data L:K)*aeval v (P b.data L)
    have y' := tangentZero (A:=A) (B:=1) (y:=x) (z:=z) g n
    have z' := tangentZero (A:=A) (B:=1) (y:=x) (z:=y) r l
    rcases h with a|⟨a,ha,he⟩
    · exact .inl ⟨⟨tangentZero a f,y',z'⟩,p⟩
    · exact .inr ⟨a,ha,he,y',z',p⟩

def blockRow {n : ℕ} (v : Fin n → Fin 4 → K) (i : Fin n) (q : Fin n × Fin 4) :=
  if i=q.1 then v i q.2 else 0

omit [CharZero K] in
theorem blockRank {n : ℕ} (v : Fin n → Fin 4 → K) (h : ∀ i, v i ≠ 0) :
    LinearIndependent K (blockRow v) := by
  rw [Fintype.linearIndependent_iff]
  intro a e i
  by_contra l
  apply h i
  funext j
  have t := congrFun e (i,j)
  simpa [Finset.sum_apply,blockRow,l] using t

theorem productRank (M : List Block)
    (u x y z : Fin M.length → Option K) (i j k : Fin M.length → K)
    (e : ∀ t, member (M.get t).data L (u t) (x t) (y t) (z t))
    (h : ∀ t, tangent (x t) (i t) ∨ ∃ a, x t=some a ∧ extra (M.get t).data L a)
    (g : ∀ t, tangent (y t) (j t)) (r : ∀ t, tangent (z t) (k t)) :
    LinearIndependent K (blockRow (fun t => differential (M.get t) L
      (u t) (x t) (y t) (z t) (i t) (j t) (k t))) :=
  blockRank _ fun t => rowNonzero _ L (e t) (h t) (g t) (r t)

end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
