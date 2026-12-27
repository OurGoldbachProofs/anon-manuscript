module
public import InterlacingAndEntropy.MatchingSelection
public import InterlacingAndEntropy.MatchingAverage
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Complex Polynomial
open scoped Real



open Finset
variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [DecidableEq Ω]
  (P : (E → Ω) → ℂ[X]) (w : E → Ω → ℝ) {d : ℕ} {x : ℝ}

def Law := (∀ e i, 0 ≤ w e i) ∧ ∀ e, ∑ i, w e i = 1

def mixture : ℂ[X] :=
  ∑ s, C (∏ e, (w e (s e) : ℂ)) * P s

def StableFamily := ∀ w : E → Ω → ℝ, Law w → ∀ z : ℂ, 0 < z.im →
  (∑ s : E → Ω, (∏ e, (w e (s e) : ℂ)) * (P s).eval z) ≠ 0

def ConjugateFamily := ∀ s z, starRingEnd ℂ ((P s).eval z) = (P s).eval (starRingEnd ℂ z)

omit [DecidableEq Ω] in
theorem eval_mixture (z : ℂ) :
    (mixture P w).eval z = ∑ s, (∏ e, (w e (s e) : ℂ)) * (P s).eval z := by
  simp only [mixture,eval_finsetSum,eval_mul,eval_C]

omit [DecidableEq Ω] in
theorem mixture_degree (hw : Law w) (hp : ∀ s, (P s).Monic) (hd : ∀ s, (P s).natDegree = d) :
    (mixture P w).Monic ∧ (mixture P w).natDegree = d := by
  have hl : (mixture P w).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by simp only [hd,natDegree_C,zero_add,le_refl])
  have hc : (mixture P w).coeff d = 1 := by
    have he (s) : (P s).coeff d = 1 := by simpa [hd] using (hp s).coeff_natDegree
    unfold mixture
    rw [finsetSum_coeff]
    simp only [coeff_C_mul,he,mul_one]
    rw [← Fintype.prod_sum (fun e i => (w e i : ℂ))]
    simp [← Complex.ofReal_sum,hw.2]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hl hc,
    natDegree_eq_of_le_of_coeff_ne_zero hl (one_ne_zero ∘ hc.symm.trans)⟩

omit [DecidableEq Ω] in
theorem mixture_split (hw : Law w) (hu : StableFamily P) (hs : ConjugateFamily P) :
    RealSplit (mixture P w) := by
  intro z hz
  rw [IsRoot.def,eval_mixture] at hz
  rcases lt_trichotomy z.im 0 with hn|he|hp
  · have he := congrArg (starRingEnd ℂ) hz
    simp only [map_sum,map_mul,map_prod,conj_ofReal,hs _,map_zero] at he
    exact False.elim (hu w hw _ (by simpa using hn) he)
  · exact he
  · exact False.elim (hu w hw _ hp hz)

def spike (i j : Ω) : ℝ := if j = i then 1 else 0

def force (e : E) (i : Ω) := Function.update w e (spike i)

variable {w}

omit [Fintype E] in
theorem Law.force_one (hw : Law w) (e : E) (i : Ω) : Law (force w e i) := by
  constructor
  · intro f j
    by_cases h : f = e
    · subst f
      simp [force,spike]
      split <;> simp
    simpa [force,h] using hw.1 f j
  · intro f
    by_cases h : f = e
    · subst f
      simp [force,spike]
    simpa [force,h] using hw.2 f

omit [Fintype E] [DecidableEq E] [DecidableEq Ω] in
theorem Law.convex {v : E → Ω → ℝ} (hw : Law w) (hv : Law v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Law (fun e i => a * w e i + b * v e i) := by
  refine ⟨fun e i => add_nonneg (mul_nonneg ha (hw.1 e i)) (mul_nonneg hb (hv.1 e i)), ?_⟩
  intro e
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,hw.2,hv.2,mul_one,mul_one,hab]

theorem force_compatible (hw : Law w) (hu : StableFamily P) (e : E) (i : Ω) :
    Compatible (mixture P (force w e i)) (mixture P w) := by
  intro a b ha hb hab z hz
  have hh := hu _ ((hw.force_one e i).convex hw ha hb hab) z hz
  rw [eval_mixture,eval_mixture,mul_sum,mul_sum,← sum_add_distrib]
  apply ne_of_eq_of_ne _ hh
  apply sum_congr rfl
  intro s _
  have he : ∀ f ∈ (univ.erase e), force w e i f (s f) = w f (s f) := by
    intro f hf
    exact congrFun (Function.update_of_ne (Finset.mem_erase.mp hf).1 _ _) _
  have hd : ∀ f ∈ (univ.erase e),
      a * force w e i f (s f) + b * w f (s f) = w f (s f) := by
    intro f hf
    rw [he f hf, ← add_mul,hab, one_mul]
  rw [← mul_prod_erase _ _ (mem_univ e),← mul_prod_erase _ _ (mem_univ e),
    ← mul_prod_erase _ _ (mem_univ e),
    prod_congr rfl (fun f hf => congrArg Complex.ofReal (he f hf)),
    prod_congr rfl (fun f hf => congrArg Complex.ofReal (hd f hf))]
  push_cast
  ring

theorem force_mean (w : E → Ω → ℝ) (e : E) (z : ℂ) :
    (mixture P w).eval z = ∑ i, (w e i : ℂ) * (mixture P (force w e i)).eval z := by
  simp_rw [eval_mixture,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single (s e)]
  · rw [← mul_prod_erase _ _ (mem_univ e), ← mul_prod_erase _ _ (mem_univ e)]
    have he : ∀ f ∈ (univ.erase e), force w e (s e) f (s f) = w f (s f) := by
      intro f hf
      exact congrFun (Function.update_of_ne (Finset.mem_erase.mp hf).1 _ _) _
    rw [prod_congr rfl (fun f hf => congrArg Complex.ofReal (he f hf))]
    simp [force,spike,mul_assoc]
  · intro i _ hi
    rw [← mul_prod_erase _ _ (mem_univ e)]
    simp [force,spike,Ne.symm hi]
  · simp

theorem choose_coordinate (hw : Law w) (hp : ∀ s, (P s).Monic)
    (hd : ∀ s, (P s).natDegree = d) (hu : StableFamily P) (hs : ConjugateFamily P)
    (hcap : Cap (mixture P w) x) (e : E) :
    ∃ i, 0 < w e i ∧ Cap (mixture P (force w e i)) x := by
  obtain ⟨hm,hn⟩ := mixture_degree P w hw hp hd
  apply select (fun i => mixture P (force w e i)) (w e) (hw.1 e)
    (fun i => (mixture_degree P _ (hw.force_one e i) hp hd).1)
    (fun i => mixture_split P _ (hw.force_one e i) hu hs) hm (mixture_split P w hw hu hs)
    _ (force_compatible P hw hu e) (force_mean P w e) hcap
  intro i
  exact (mixture_degree P _ (hw.force_one e i) hp hd).2.trans hn.symm

theorem spike_mixture (s : E → Ω) : mixture P (fun e => spike (s e)) = P s := by
  unfold mixture
  rw [sum_eq_single s]
  · simp [spike]
  · intro t _ hn
    obtain ⟨e,he⟩ := Function.ne_iff.mp hn
    rw [prod_eq_zero (mem_univ e) (by simp [spike,he]),map_zero,zero_mul]
  · simp

/-- Iterated selection for a finite product distribution. The assignment
is supported by the original law, including when some masses vanish. -/
theorem independent (hw : Law w) (hp : ∀ s, (P s).Monic)
    (hd : ∀ s, (P s).natDegree = d) (hu : StableFamily P) (hs : ConjugateFamily P)
    (hcap : Cap (mixture P w) x) :
    ∃ s, (∀ e, 0 < w e (s e)) ∧ Cap (P s) x := by
  have claim (T : Finset E) :
      ∃ v, Law v ∧ Cap (mixture P v) x ∧
        (∀ e ∈ T, ∃ i, 0 < w e i ∧ v e = spike i) ∧ ∀ e ∉ T, v e = w e := by
    induction T using Finset.induction_on with
    | empty => exact ⟨w,hw,hcap,by simp,by simp⟩
    | @insert e T he ih =>
      obtain ⟨v,hv,hc,hf,hg⟩ := ih
      obtain ⟨i,hi,hi'⟩ := choose_coordinate P hv hp hd hu hs hc e
      refine ⟨force v e i,hv.force_one e i,hi',?_,?_⟩
      · intro f h
        rcases Finset.mem_insert.mp h with rfl|h'
        · exact ⟨i,by rwa [← hg _ he],by simp [force]⟩
        have hne : f ≠ e := fun eq => he (eq ▸ h')
        simpa [force,hne] using hf f h'
      · intro f h
        simp only [mem_insert,not_or] at h
        simpa [force,h.1] using hg f h.2
  obtain ⟨v,_,hc,hf,_⟩ := claim univ
  choose s hp' he using fun e => hf e (mem_univ e)
  rw [show v = (fun e => spike (s e)) from funext he,spike_mixture] at hc
  exact ⟨s,hp',hc⟩

end InterlacingAndEntropy.Matching
