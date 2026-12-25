import AlgebraicLifting.MixedVolume.Perturbation

/-! # Kronecker specialization and polynomial kernels

For a finite set of exponent vectors, choose a base larger than every
digit. After the substitution, a highest active power argument works
uniformly in all sufficiently large multidegrees. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Finset

theorem digits_sum {n : ℕ} (B : ℕ) (e : Fin n → ℕ) :
    Nat.ofDigits B (List.ofFn e) = ∑ i, e i * B ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Nat.ofDigits_cons,ih,Fin.sum_univ_succ,mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

variable {α ι K : Type} [Field K]

def code [Fintype α] (b e : α → ℕ) := ∑ i, e i * b i

theorem kronecker_weights [Fintype α] (s : Finset (α → ℕ)) :
    ∃ B : ℕ, 1 < B ∧ ∃ b : α → ℕ, (∀ i, b i = B ^ (Fintype.equivFin α i).val) ∧
      (∀ i, 0 < b i) ∧ Function.Injective b ∧ Set.InjOn (code b) (s : Set (α → ℕ)) := by
  classical
  let m := s.sup (fun e => univ.sup e)
  let B := m + 2
  have hB : 1 < B := by omega
  let r := Fintype.equivFin α
  let b (i) := B ^ (r i).val
  have hb : Function.Injective b := fun _ _ h =>
    r.injective (Fin.ext ((pow_right_strictMono₀ hB).injective h))
  refine ⟨B,hB,b,fun _ => rfl,fun _ => pow_pos (by omega) _,hb,?_⟩
  have hd (e : α → ℕ) : code b e = Nat.ofDigits B (List.ofFn (e ∘ r.symm)) := by
    rw [code,← r.symm.sum_comp,digits_sum]
    simp [b]
  have hlt (e : α → ℕ) (he : e ∈ s) : ∀ x ∈ List.ofFn (e ∘ r.symm), x < B := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have : e (r.symm j) ≤ m := (Finset.le_sup (f := e) (mem_univ _)).trans
      (Finset.le_sup (f := fun f => univ.sup f) he)
    simp only [Function.comp_apply]
    omega
  intro e he f hf h
  rw [hd,hd] at h
  have eq := List.ofFn_injective (Nat.ofDigits_inj_of_len_eq hB (by simp)
    (hlt e he) (hlt f hf) h)
  exact funext fun i => by simpa using congrFun eq (r i)

variable {P : ι → Poly ι} {B : Set (ι → ℝ)} {J W : Family ι K} {i : ι}

def coefficientRow (A : α → MvPolynomial ι K) (b : α → ℕ) (w : ℕ → MvPolynomial ι K)
    (d : ℕ) (a : α) := if b a ≤ d then A a * w (d - b a) else 0

/-- Homogeneous polynomial vector in the kernel, read coefficient by coefficient. -/
def PencilKernel [Fintype α] (J : Family ι K) (i : ι) (A : α → MvPolynomial ι K)
    (b : α → ℕ) (n : ι →₀ ℕ) (w : ℕ → MvPolynomial ι K) : Prop :=
  ∀ d, ∑ a, coefficientRow A b w d a ∈ J (n + step i)

variable [Fintype α] {A : α → MvPolynomial ι K} {b : α → ℕ}

theorem PencilKernel.mul (hj : Stable P J) {n : ι →₀ ℕ} {w : ℕ → MvPolynomial ι K}
    (hk : PencilKernel J i A b n w) {g} (hg : g ∈ slice K (P i).body) :
    PencilKernel J i A b (n + step i) (fun d => g * w d) := by
  intro d
  have h := hj i g hg _ _ (hk d)
  rw [Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [coefficientRow,mul_ite,mul_zero,mul_left_comm (A a) g]

/-- Equivalent to descending from a kernel vector of minimal degree:
multiplication by the largest active coefficient decreases the degree.
The multidegree is allowed to increase in this descent. -/
theorem pencil_injective (hw : Stable P W) (hj : Stable P J)
    (hA : ∀ a, A a ∈ slice K (P i).body) (hb : Function.Injective b) (r : ℕ)
    (ha : ∀ n : ι →₀ ℕ, r ≤ n i → ∀ p ∈ W n,
      (∀ a, A a * p ∈ J (n + step i)) → p ∈ J n)
    (N : ℕ) {n : ι →₀ ℕ} (hn : r ≤ n i) {w : ℕ → MvPolynomial ι K}
    (hs : ∀ d, w d ∈ W n) (ht : ∀ d ≥ N, w d ∈ J n) (hk : PencilKernel J i A b n w) :
    ∀ d, w d ∈ J n := by
  classical
  induction N generalizing w n with
  | zero => exact fun d => ht d (Nat.zero_le _)
  | succ N ih =>
    by_contra! h
    obtain ⟨d,hd⟩ := h
    let S := univ.filter fun a => ∃ j, A a * w j ∉ J (n + step i)
    have hS : S.Nonempty := by
      by_contra hh
      apply hd
      refine ha n hn _ (hs d) fun a => ?_
      by_contra h
      exact hh ⟨a,mem_filter.mpr ⟨mem_univ a,d,h⟩⟩
    obtain ⟨a,hmem,hmax⟩ := exists_max_image S b hS
    obtain ⟨l,hl⟩ := (mem_filter.mp hmem).2
    have htop : A a * w N ∈ J (n + step i) := by
      let t := N + b a
      have hr : ∑ j ∈ univ.erase a, coefficientRow A b w t j ∈ J (n + step i) := by
        apply Submodule.sum_mem
        intro j hj'
        have hne := (mem_erase.mp hj').1
        rw [coefficientRow]
        split
        · by_cases h' : b j < b a
          · exact hj i _ (hA j) _ _ (ht _ (by unfold t; omega))
          by_contra bad
          have hle := hmax j (mem_filter.mpr ⟨mem_univ _,_,bad⟩)
          exact hne (hb (le_antisymm hle (le_of_not_gt h')))
        exact Submodule.zero_mem _
      have hsum := hk t
      rw [← sum_erase_add _ _ (mem_univ a)] at hsum
      simpa [coefficientRow,t] using ((J _).add_mem_iff_right hr).mp hsum
    apply hl
    refine ih (n := n + step i) (hn.trans (by rw [Finsupp.add_apply]; exact le_self_add))
      (fun j => hw i _ (hA a) _ _ (hs j)) ?_ (hk.mul hj (hA a)) l
    intro k h
    rcases h.eq_or_lt with rfl | hk'
    · exact htop
    exact hj i _ (hA a) _ _ (ht k hk')

end AlgebraicLifting.MixedVolume
