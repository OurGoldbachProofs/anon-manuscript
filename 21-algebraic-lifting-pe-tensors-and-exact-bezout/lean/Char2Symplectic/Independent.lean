import Char2Symplectic.PathSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Filter
open Module Submodule Matrix

variable {K J V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Peel off an indexed basis. Repetitions of the same matrix at
different indices are allowed. -/
theorem basisPeel [FiniteDimensional K V] (v : J → V) (s : Finset J) :
    ∃ t : Finset J, t ⊆ s ∧ t.card ≤ finrank K V ∧
      ∀ j ∈ s, v j ∈ Submodule.span K (v '' (t : Set J)) := by
  classical
  obtain ⟨b,hb,_,cover,ind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K v) (Set.empty_subset (s : Set J))
  have fin := s.finite_toSet.subset hb
  let t := fin.toFinset
  have he : (t : Set J) = b := fin.coe_toFinset
  rw [← he] at ind cover hb
  have hh : LinearIndependent K (fun i : t => v i.val) := ind
  exact ⟨t,hb,by simpa using hh.fintype_card_le_finrank,
    fun j hj => cover (Set.mem_image_of_mem v hj)⟩

/-- Disjoint groups can all synthesize the very same remaining entry.
The chosen entry is selected after the list of matrices is given. -/
theorem simultaneousCopies [FiniteDimensional K V] (v : J → V)
    (r : ℕ) (s : Finset J) (size : r * finrank K V < s.card) :
    ∃ j ∈ s, ∃ g : Fin r → Finset J,
      (∀ a, g a ⊆ s) ∧ (∀ a b, a ≠ b → Disjoint (g a) (g b)) ∧
      ∀ a, ∃ c : J → K, ∑ i ∈ g a, c i • v i = v j := by
  classical
  induction r generalizing s with
  | zero =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.card by simpa using size)
    exact ⟨j,hj,Fin.elim0,fun a => Fin.elim0 a,fun a => Fin.elim0 a,fun a => Fin.elim0 a⟩
  | succ r ih =>
    obtain ⟨t,sub,card,cover⟩ := basisPeel (K := K) v s
    have smaller : r * finrank K V < (s \ t).card := by
      rw [Finset.card_sdiff_of_subset sub]
      rw [Nat.succ_mul] at size
      omega
    obtain ⟨j,hj,g,gs,dis,rep⟩ := ih (s \ t) smaller
    have js := (Finset.mem_sdiff.mp hj).1
    have away (a : Fin r) : Disjoint t (g a) :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (gs a hy)).2 hx
    refine ⟨j,js,Fin.cases t g,?_,?_,?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => exact sub
      | succ a => exact (gs a).trans Finset.sdiff_subset
    · intro a b h
      cases a using Fin.cases <;> cases b using Fin.cases
      · exact False.elim (h rfl)
      · exact away _
      · exact (away _).symm
      · exact dis _ _ (fun e => h (congrArg Fin.succ e))
    · intro a
      cases a using Fin.cases with
      | zero => exact (mem_span_image_finset_iff_exists_fun' K).mp (cover j js)
      | succ a => exact rep a

theorem independentBlocks {d r : ℕ}
    (M : J → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) K)
    (s : Finset J) (size : r * (2*d*(2*d)) < s.card) :
    ∃ j ∈ s, ∃ g : Fin r → Finset J,
      (∀ a, g a ⊆ s) ∧ (∀ a b, a ≠ b → Disjoint (g a) (g b)) ∧
      ∀ a, ∃ c : J → K, ∑ i ∈ g a, c i • M i = M j := by
  apply simultaneousCopies
  simpa [Module.finrank_matrix] using size

omit [Module K V] in
/-- A replicated port sees the same incoming vector at every copy.
Summing the equations gives exactly the equation of the target row.
After the reduced system is nonsingular, the individual copy equations
recover zero even when their coefficients vanish. -/
theorem expandRows {I A : Type} [Fintype I] (M : J → Matrix I I K)
    (B : Matrix I I K) (g : A → Finset J) (c : A → J → K)
    (copy : ∀ a, ∑ i ∈ g a, c a i • M i = B)
    (t : A → K) (source : V → (A → I → K) → A → I → K)
    (zero : ∀ a, source 0 0 a = 0)
    (root : V → (A → I → K) → Prop)
    (reduced : ∀ z u, root z u → (∀ a, u a = t a • B.mulVec (source z u a)) →
      z = 0 ∧ u = 0)
    (z : V) (x : A → J → I → K) (u : A → I → K)
    (sum : ∀ a, u a = ∑ i ∈ g a, x a i)
    (hz : root z u)
    (rows : ∀ a, ∀ i ∈ g a, x a i = (t a * c a i) • (M i).mulVec (source z u a)) :
    z = 0 ∧ ∀ a, ∀ i ∈ g a, x a i = 0 := by
  have e (a : A) : u a = t a • B.mulVec (source z u a) := by
    rw [sum a,← copy a,Matrix.sum_mulVec,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [rows a i hi,Matrix.smul_mulVec,smul_smul]
  obtain ⟨rfl,rfl⟩ := reduced z u hz e
  exact ⟨rfl,fun a i hi => by rw [rows a i hi,zero,mulVec_zero,smul_zero]⟩

/-- Copies of a path with both, only the left, and only the right
root edge remove all returns to the same endpoint. -/
theorem crossOnly [CharP K 2] (a b forward reverse : V) :
    (a + b + forward + reverse) + a + b = forward + reverse := by
  calc
    _ = (a+a)+(b+b)+(forward+reverse) := by abel
    _ = _ := by
      have h (x : V) : x+x = 0 := by rw [← two_smul K x,CharTwo.two_eq_zero,zero_smul]
      rw [h,h,zero_add,zero_add]

end Char2Symplectic.Filter
