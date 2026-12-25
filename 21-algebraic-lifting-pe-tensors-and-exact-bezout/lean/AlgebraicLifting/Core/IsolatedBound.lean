import AlgebraicLifting.Core.ParameterGrowth
import AlgebraicLifting.Core.Isolation

noncomputable section
namespace AlgebraicLifting.Core
open MvPolynomial
variable {K S ι : Type} [Field K] [Fintype S] [Fintype ι]

/-- No assumption on the Jacobian or on the number of branches over a point.
One prime avoiding the deformation parameter suffices at each point. -/
theorem boundOfPrimes (f : ι → MvPolynomial ι K) (D : ι → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D i) (x : S → ι → K) (hx : Function.Injective x)
    (h : ∀ s, ∃ P : Ideal (MvPolynomial (Option ι) K), P.IsPrime ∧
      (∀ i, rename some (f i) + X none * rename some (X i ^ D i) ∈ P) ∧
      P ≤ RingHom.ker (eval (Option.elim · 0 (x s))) ∧ X none ∉ P) :
    Fintype.card S ≤ ∏ i, D i := by
  classical
  choose P hp hf hm ht using h
  let I := ⨅ s, P s
  let Q := Ideal.Quotient.mkₐ K I
  let E := Q.comp (rename some)
  let t := Q (X none)
  have hz (i) : E (f i) + t * E (X i ^ D i) = 0 := by
    change Q (rename some (f i)) + Q (X none) * Q (rename some (X i ^ D i)) = 0
    rw [← map_mul,← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_iInf.mpr fun s => hf s i)
  have hr (a) : t * a = 0 → a = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    intro hb
    change Q (X none) * Q b = 0 at hb
    rw [← map_mul] at hb
    have hmem : X none * b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_iInf.mpr fun s =>
      ((hp s).mem_or_mem (Ideal.mem_iInf.mp hmem s)).resolve_left (ht s))
  choose p he using fun s => interpolate x hx (fun z => if z = s then 1 else 0)
  refine parameterBound E t f D hd hz p hr ?_
  intro c a ha s
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  let θ := fun i : Option ι => Option.elim i 0 (x s)
  let F := (∑ j, c j • (rename some (p j) : MvPolynomial (Option ι) K)) + X none * b
  have heq : Q F = 0 := by
    simp only [F,map_add,map_sum,map_smul,map_mul]
    exact ha
  have hF : F ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp heq
  have hv : eval θ F = 0 := hm s (Ideal.mem_iInf.mp hF s)
  have ev (j) : eval θ (rename some (p j)) = if s = j then 1 else 0 := by
    rw [eval_rename]; exact congrFun (he j) s
  unfold F at hv
  rw [map_add,map_sum,map_mul,eval_X,show θ none = 0 from rfl,zero_mul,add_zero] at hv
  simpa [smul_eq_C_mul,ev,mul_ite] using hv

/-- Distinct isolated zeros, including singular points. Other components
can have arbitrary dimension. Isolation is tested on generic points that
specialize to the given zero. -/
theorem isolatedBezout (f : ι → MvPolynomial ι K) (D : ι → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ D i) (x : S → ι → K) (hx : Function.Injective x)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hi : ∀ s (E : Type) [Field E] [Algebra K E] (t : ι → E),
      IntermediateField.adjoin K (Set.range t) = ⊤ → (∀ i, aeval t (f i) = 0) →
      (∀ a : MvPolynomial ι K, aeval t a = 0 → eval (x s) a = 0) → Algebra.IsAlgebraic K E) :
    Fintype.card S ≤ ∏ i, D i :=
  boundOfPrimes f D hd x hx fun s =>
    isolatedPrime f (fun i => X i ^ D i) (x s) (hz s) (hi s)

end AlgebraicLifting.Core
