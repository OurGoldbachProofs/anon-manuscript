import Char2Symplectic.AdjacentJets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear factor forces its input, the input acted on by the
neighbour, and a proper suffix into the same small kernel. At the
third coefficient the last suffix would have to stay in a plane. -/
theorem noLinear [CharP K 2] (B L D : End K V) (v : V) (a b c d : K)
    (nv : v ≠ 0)
    (dv : D v = 0) (db : D (B v) = 0) (hit : D (L (B v)) = v)
    (first : L v = a • v + b • B v)
    (second : B (B v) = c • v + d • B v)
    (third : B (L v) + L (B v) = d • L v) : False := by
  have h := congrArg D third
  simp [first,second,dv,db,hit] at h
  exact nv h

/-- Every eigenvector seen at the end of a cyclic input in the
commuting case needs an eigenspace of dimension at least two. -/
theorem needTwin [FiniteDimensional K V] (A B P : End K V)
    (v : V) (c : K) (nonzero : P v ≠ 0)
    (pre : A (P v) = P (A v)) (ev : B (P v) = c • P v)
    (next : B (P (A v)) = c • P (A v))
    (separate : ∀ d : K, A (P v) ≠ d • P v) :
    2 ≤ finrank K (LinearMap.ker (B - c • LinearMap.id)) := by
  let W := LinearMap.ker (B - c • LinearMap.id)
  let x : W := ⟨P v,by simp [W,LinearMap.mem_ker,ev]⟩
  let y : W := ⟨A (P v),by simp [W,LinearMap.mem_ker,pre,next]⟩
  have ind : LinearIndependent K ![x,y] := by
    rw [Fintype.linearIndependent_iff]
    intro a h
    have z := congrArg W.subtype h
    simp [Fin.sum_univ_succ,x,y] at z
    by_cases eq : a 1 = 0
    · simp [eq,nonzero] at z
      intro i
      fin_cases i <;> assumption
    exfalso
    apply separate (-(a 1)⁻¹ * a 0)
    have hx : a 1 • A (P v) = -(a 0 • P v) := eq_neg_of_add_eq_zero_right z
    calc
      _ = (a 1)⁻¹ • (a 1 • A (P v)) := (inv_smul_smul₀ eq _).symm
      _ = _ := by rw [hx,smul_neg,smul_smul,neg_mul,neg_smul]
  simpa using ind.fintype_card_le_finrank

/-- At the exceptional scalar a rank-one update leaves the full
old kernel fixed and adds a third independent vector. -/
theorem exceptionalTail [FiniteDimensional K V] (D T : End K V)
    (f : V →ₗ[K] K) (x y u v : V) (c : K)
    (fix : ∀ w, T w = D w + (c * f w) • v)
    (killX : D x = 0) (killY : D y = 0) (liftU : D u = v)
    (fx : f x = 0) (fy : f y = 0) (fu : c * f u = -1)
    (nv : v ≠ 0) (ind : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0)
    (small : finrank K (LinearMap.ker T) ≤ 2) : False := by
  let W := LinearMap.ker T
  let m : Fin 3 → W := ![⟨x,by simp [W,LinearMap.mem_ker,fix,killX,fx]⟩,
    ⟨y,by simp [W,LinearMap.mem_ker,fix,killY,fy]⟩,
    ⟨u,by simp [W,LinearMap.mem_ker,fix,liftU,fu]⟩]
  have li : LinearIndependent K m := by
    rw [Fintype.linearIndependent_iff]
    intro a h
    have z := congrArg W.subtype h
    simp [Fin.sum_univ_succ,m] at z
    have q := congrArg D z
    simp [killX,killY,liftU,nv] at q
    simp [q] at z
    obtain ⟨hx,hy⟩ := ind _ _ z
    intro i
    fin_cases i <;> assumption
  have l : 3 ≤ finrank K W := by simpa using li.fintype_card_le_finrank
  exact (Nat.not_succ_le_self 2) (l.trans small)

end Char2Symplectic.Spectrum
