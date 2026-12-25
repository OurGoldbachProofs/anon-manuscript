import Char2Symplectic.Initial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve
open Matrix Polynomial
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem diagonalFailure {T : Matrix ι ι K[X]}
    (h : UniversalTest (RingHom.id K) 1 (fun M => Mᵀ = M) T)
    (a : ι → K) (hs : Function.Surjective a) : fails T (diagonal a) := by
  apply h _ (by simp)
  intro t
  obtain ⟨i,hi⟩ := hs (-t)
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Pi.single i 1, by simp, ?_⟩
  rw [add_mulVec,smul_mulVec,one_mulVec]
  funext j
  by_cases he : j = i
  · subst j; simp [hi]
  simp [he]

theorem diagTerms (a : ι → K) (i : ι) (ha : ∀ j, j ≠ i → a j ≠ 0)
    (v : ι → K) (hv : v ≠ 0) (he : diagonal a *ᵥ v = 0) :
    v i ≠ 0 ∧ ∀ j, j ≠ i → v j = 0 := by
  have h (j) (hj : j ≠ i) : v j = 0 := by
    have hr := congrFun he j
    rw [mulVec_diagonal,Pi.zero_apply] at hr
    exact (mul_eq_zero.mp hr).resolve_left (ha j hj)
  refine ⟨fun hz => hv ?_,h⟩
  funext j
  by_cases hj : j = i
  · subst j; exact hz
  exact h j hj

omit [DecidableEq ι] in
theorem singleSupport (M : Matrix ι ι K) (v : ι → K) {i : ι}
    (h : ∀ j, j ≠ i → v j = 0) (j : ι) : (M *ᵥ v) j = M j i * v i := by
  classical
  exact Finset.sum_eq_single i (fun l _ hl => by rw [h l hl,mul_zero]) (by simp)

theorem separate {T : Matrix ι ι K[X]} (ht : Tᵀ = T)
    (a b : ι → K) (j : ι) (hd : a j ≠ b j) (hs : ∀ k, k ≠ j → a k = b k)
    (v w : ι → K[X]) (hv : (C.mapMatrix (diagonal a) + T) *ᵥ v = 0)
    (hw : (C.mapMatrix (diagonal b) + T) *ᵥ w = 0) :
    v j = 0 ∨ w j = 0 := by
  let M := C.mapMatrix (diagonal a) + T
  have hm : Mᵀ = M := by
    rw [show M = _ + _ from rfl,transpose_add,ht,
      show (C.mapMatrix (diagonal a))ᵀ = C.mapMatrix (diagonal a) from
        congrArg C.mapMatrix (diagonal_transpose a)]
  have hz : v ⬝ᵥ (C.mapMatrix (diagonal a) - C.mapMatrix (diagonal b)) *ᵥ w = 0 := by
    rw [← add_sub_add_right_eq_sub _ _ T,sub_mulVec,hw,sub_zero,dotProduct_mulVec,
      ← mulVec_transpose,hm,hv,zero_dotProduct]
  have hm' : C.mapMatrix (diagonal a) - C.mapMatrix (diagonal b) =
      diagonal (fun i => C (a i - b i)) := by
    ext i k
    by_cases h : i = k
    · subst k; simp
    simp [h]
  rw [hm',dotProduct,Finset.sum_eq_single j] at hz
  · rw [mulVec_diagonal] at hz
    rw [mul_eq_zero,mul_eq_zero] at hz
    exact hz.imp_right (fun h => h.resolve_left (by exact C_ne_zero.mpr (sub_ne_zero.mpr hd)))
  · intro k _ hk; simp [mulVec_diagonal,hs k hk]
  simp

theorem extraEntry {T : Matrix ι ι K[X]} {U : Matrix ι ι K[X]} {n : ℕ}
    (hn : 0 < n) (ht : T = (X : K[X])^n • U) (he : term T n = atPoint U 0)
    (i j : ι) (a : ι → K) (ha : ∀ k, k ≠ i → a k ≠ 0)
    (v : ι → K[X]) (hv : (C.mapMatrix (diagonal a) + T) *ᵥ v = 0)
    (hne : (fun k => eval 0 (v k)) ≠ 0) (hz : v j = 0) :
    term T n j i = 0 := by
  rw [ht] at hv
  obtain ⟨h1,h2⟩ := kernelTerms hn hv
  obtain ⟨h3,h4⟩ := diagTerms a i ha _ hne h1
  have h := congrFun h2 j
  rw [Pi.add_apply,mulVec_diagonal,hz,coeff_zero,mul_zero,zero_add,
    singleSupport _ _ h4,Pi.zero_apply] at h
  rw [he]
  exact (mul_eq_zero.mp h).resolve_right h3

theorem diagonalFirst {T : Matrix ι ι K[X]} {U : Matrix ι ι K[X]} {n : ℕ}
    (hn : 0 < n) (ht : T = (X : K[X])^n • U) (he : term T n = atPoint U 0)
    (i : ι) (a : ι → K) (ha : ∀ k, k ≠ i → a k ≠ 0) (hi : a i = 0)
    (hf : fails T (diagonal a)) : term T n i i = 0 := by
  obtain ⟨v,w,hv,h1,h2⟩ := obstruction hn ht he hf
  obtain ⟨h3,h4⟩ := diagTerms a i ha v hv h1
  have h := congrFun h2 i
  rw [Pi.add_apply,mulVec_diagonal,hi,zero_mul,zero_add,singleSupport _ _ h4,Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right h3

variable [Fintype K] [DecidableEq K]

/-- A duplicate diagonal value can be changed independently. -/
theorem symmetricExtra (hq : 2 < Fintype.card K) (T : Matrix (Option K) (Option K) K[X])
    (ht : Tᵀ = T) (h0 : atPoint T 0 = 0) (h1 : atPoint T 1 = 1) :
    ¬ UniversalTest (RingHom.id K) 1 (fun M => Mᵀ = M) T := by
  classical
  intro h
  obtain ⟨n,U,hn,hU,he,hne⟩ := firstTerm (nonconstant one_ne_zero h1) h0
  obtain ⟨c,hc,hc'⟩ : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
    obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({0,1} : Finset K).card < Finset.univ.card by simpa using hq)
    exact ⟨c,by simpa using hc⟩
  apply hne
  apply Matrix.ext
  intro j i
  suffices H : ∀ k, k ≠ i → term T n k i = 0 ∧ term T n i i = 0 by
    by_cases hj : j = i
    · subst j
      obtain ⟨k,hk⟩ := exists_ne i
      exact (H k hk).2
    exact (H j hj).1
  intro k hk
  let e := Equiv.swap k (none : Option K)
  have hi : e i ≠ none := fun hh => hk (e.injective (by simpa [e] using hh.symm))
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists.mp hi
  let a (t : K) (l : Option K) := ((e l).map (fun u => u-x)).getD t
  have hs (t) : Function.Surjective (a t) := by
    intro y
    obtain ⟨l,hl⟩ := e.surjective (some (y+x))
    exact ⟨l,by simp [a,hl]⟩
  have ha (t) (h' : t ≠ 0) (l) (hl : l ≠ i) : a t l ≠ 0 := by
    unfold a
    cases hle : e l with
    | none => exact h'
    | some y =>
      change y-x ≠ 0
      exact sub_ne_zero.mpr (fun hy => hl (e.injective (by rw [← hx,hle,hy])))
  have hf (t) := diagonalFailure h _ (hs t)
  refine ⟨?_,diagonalFirst hn hU he i _ (ha 1 one_ne_zero) (by simp [a,← hx]) (hf 1)⟩
  obtain ⟨v,hv,hv'⟩ := primitive (hf 1)
  obtain ⟨w,hw,hw'⟩ := primitive (hf c)
  have hdiff : a 1 k ≠ a c k := by simp [a,e,hc'.symm]
  have ho (l) (hl : l ≠ k) : a 1 l = a c l := by
    have h' : e l ≠ none := fun hh => hl (e.injective (by simpa [e] using hh))
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists.mp h'
    simp [a,← hy]
  rcases separate ht _ _ k hdiff ho v w hv hw with h'|h'
  · exact extraEntry hn hU he i k _ (ha 1 one_ne_zero) _ hv hv' h'
  exact extraEntry hn hU he i k _ (ha c hc) _ hw hw' h'

end Char2Symplectic.Curve
