import AlgebraicLifting.GTheorem.Differential

/-! Coefficient derivations and Frobenius splitting for a face ring. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical

variable {σ K : Type} [Field K]

abbrev Poly (σ K : Type) [Field K] := MvPolynomial σ K

def cut (S : Finset σ) : Poly σ K →ₐ[K] Poly σ K :=
  bind₁ fun i => if i ∈ S then X i else 0

theorem cut_X (S : Finset σ) (i : σ) :
    cut (K := K) S (X i) = if i ∈ S then X i else 0 :=
  bind₁_X_right _ _

theorem cut_mono (S : Finset σ) (m : σ →₀ ℕ) (a : K) :
    cut S (monomial m a) = if m.support ⊆ S then monomial m a else 0 := by
  rw [monomial_eq,map_mul,show cut S (C a) = C a from (cut S).commutes a]
  unfold Finsupp.prod
  rw [map_prod]
  split
  next h =>
    exact congrArg (C a * ·) (prod_congr rfl fun i hi => by rw [map_pow,cut_X,ite_eq_left (h hi)])
  next h =>
    obtain ⟨i,hi,hs⟩ := not_subset.mp h
    rw [prod_eq_zero hi (by rw [map_pow,cut_X,ite_eq_right hs,zero_pow (Finsupp.mem_support_iff.mp hi)]),
      mul_zero]

def onTerms (F : (σ →₀ ℕ) → K →+ Poly σ K) : Poly σ K →+ Poly σ K :=
  AddMonoidHom.mk' (fun p => Finsupp.liftAddHom F p.coeff)
    (fun p q => map_add (Finsupp.liftAddHom F) p.coeff q.coeff)

theorem onTerms_apply (F : (σ →₀ ℕ) → K →+ Poly σ K) (m : σ →₀ ℕ) (a : K) :
    onTerms F (monomial m a) = F m a :=
  Finsupp.liftAddHom_apply_single F m a

def coeffD (D : Diff K) : Poly σ K →+ Poly σ K :=
  onTerms fun m => (monomial m).toAddMonoidHom.comp D.toAddMonoidHom

theorem coeffD_mono (D : Diff K) (m : σ →₀ ℕ) (a : K) :
    coeffD D (monomial m a) = monomial m (D.toAddMonoidHom a) := onTerms_apply _ _ _

theorem coeffD_cut (D : Diff K) (S : Finset σ) (p : Poly σ K) :
    coeffD D (cut S p) = cut S (coeffD D p) := by
  induction p using MvPolynomial.induction_on' with
  | add => simp only [map_add, *]
  | monomial m a => rw [cut_mono,coeffD_mono,cut_mono]; split <;> simp [coeffD_mono]

theorem coeffD_mul (D : Diff K) (p q : Poly σ K) :
    coeffD D (p*q) = coeffD D p * q + p * coeffD D q := by
  induction p using MvPolynomial.induction_on' with
  | add => simp only [map_add,add_mul, *,add_add_add_comm]
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add => simp only [map_add,mul_add, *,add_add_add_comm]
    | monomial n b => simp only [monomial_mul_monomial,coeffD_mono,D.rule,map_add]

variable [CharP K 2]

theorem coeffD_sq (D : Diff K) (p : Poly σ K) : coeffD D (p^2) = 0 := by
  rw [sq,coeffD_mul,mul_comm p,CharTwo.add_self_eq_zero]

def Twist (K : Type) := K

instance : AddCommGroup (Twist K) := inferInstanceAs (AddCommGroup K)
instance : Module K (Twist K) := Module.compHom K (frobenius K 2)

theorem split_coeff (K : Type) [Field K] [CharP K 2] :
    ∃ g : K →+ K, (∀ a, g (a^2) = a) ∧ ∀ a b, g (a^2*b) = a*g b := by
  let f : K →ₗ[K] Twist K :=
    { toFun := fun a => a^2
      map_add' := fun a b => add_pow_char a b 2
      map_smul' := fun a b => mul_pow a b 2 }
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr (frobenius K 2).injective)
  exact ⟨AddMonoidHom.mk' (fun a => g a) (fun a b => g.map_add a b),
    fun a => DFunLike.congr_fun hg a,fun a b => g.map_smul a b⟩

def halve (g : K →+ K) : Poly σ K →+ Poly σ K :=
  onTerms fun m => if h : ∃ n, m = n+n then
    (monomial h.choose).toAddMonoidHom.comp g else 0

omit [CharP K 2] in
theorem halve_even (g : K →+ K) (m : σ →₀ ℕ) (a : K) :
    halve g (monomial (m+m) a) = monomial m (g a) := by
  have h : ∃ n, m+m = n+n := ⟨_,rfl⟩
  have e : h.choose = m := by
    ext i
    have he := DFunLike.congr_fun h.choose_spec i
    simp only [Finsupp.add_apply] at he
    omega
  rw [halve,onTerms_apply,dite_eq_left h,e]
  rfl

omit [CharP K 2] in
theorem halve_odd (g : K →+ K) {m : σ →₀ ℕ} (h : ¬ ∃ n, m = n+n) (a : K) :
    halve g (monomial m a) = 0 := by
  rw [halve,onTerms_apply,dite_eq_right h]
  rfl

omit [CharP K 2] in
theorem halve_cut (g : K →+ K) (S : Finset σ) (p : Poly σ K) :
    halve g (cut S p) = cut S (halve g p) := by
  induction p using MvPolynomial.induction_on' with
  | add => simp only [map_add, *]
  | monomial m a =>
    by_cases h : ∃ n, m = n+n
    · obtain ⟨n,rfl⟩ := h
      have e : (n+n).support = n.support := by ext; simp
      rw [cut_mono,e,halve_even,cut_mono]; split <;> simp [halve_even]
    rw [cut_mono,halve_odd g h,map_zero]; split <;> simp [halve_odd g h]

theorem halve_mul {g : K →+ K} (hg : ∀ a b, g (a^2*b) = a*g b) (p q : Poly σ K) :
    halve g (p^2*q) = p * halve g q := by
  induction p using MvPolynomial.induction_on' with
  | add => simp only [add_pow_char _ _ 2,add_mul,map_add, *]
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add => simp only [mul_add,map_add, *]
    | monomial n b =>
      rw [sq,monomial_mul_monomial,monomial_mul_monomial,← sq]
      by_cases h : ∃ t, n = t+t
      · obtain ⟨t,rfl⟩ := h
        rw [add_add_add_comm,halve_even,halve_even,hg,monomial_mul_monomial]
      have hn : ¬ ∃ t, m+m+n = t+t := by
        rintro ⟨t,ht⟩
        apply h
        refine ⟨t-m,?_⟩
        ext i
        have he := DFunLike.congr_fun ht i
        simp only [Finsupp.add_apply,Finsupp.tsub_apply] at he ⊢
        omega
      rw [halve_odd g hn,halve_odd g h,mul_zero]

end AlgebraicLifting.GTheorem
