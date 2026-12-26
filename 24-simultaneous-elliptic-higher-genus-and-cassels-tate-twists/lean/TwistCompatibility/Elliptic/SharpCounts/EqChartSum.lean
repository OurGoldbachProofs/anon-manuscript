import TwistCompatibility.Elliptic.SharpCounts.EqRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

open Boundary
variable {m g l d r : ℕ} [CharP K 2] [Fintype K]
local notation "q" => Fintype.card K
variable (A : Family K n m g l) (I : Finset (Fin m)) (P : Finset (Fin n))
variable {S : Type} [Fintype S] (f : S → Freq K n m) (hf : Function.Injective f)
    (hi : I.card = d) (hp : P.card = g+d+r)
    (hstr : ∀ s, A.stratum d r (f s)) (hsel : ∀ s, A.selected (f s) I)
    (he : ∀ s, (A.block I P (f s)).det ≠ 0)

include hf hi hp hstr hsel he in
omit [Fintype K] in
theorem small_fiber
    (hw : ∀ s t, ∀ i : ↥I, (f s).2 i = (f t).2 i)
    (ht : ∀ s t, ∀ i : ↥P, (f s).1 i = (f t).1 i) : Fintype.card S ≤ 2^n := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    let z (j : Pencil.Free P) (s : S) := (f s).1 j
    let w (s : S) (j : Pencil.Free P) : Set.range (z j) := ⟨_,Set.mem_range_self s⟩
    have hw' : Function.Injective w := by
      intro s t e
      apply hf
      apply A.unique (hstr s) (hstr t) hi (hsel s) _ (hw s t)
      funext i
      by_cases hmem : i ∈ P
      · exact ht s t ⟨i,hmem⟩
      exact congrArg Subtype.val (congrFun e (⟨i,mem_compl.mpr hmem⟩ : Pencil.Free P))
    refine (Fintype.card_le_of_injective w hw').trans ?_
    rw [Fintype.card_pi]
    refine (prod_le_prod fun j _ =>
      coordinates A I P f hi hp hstr he hw ht j).trans ?_
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_right (by decide) (by simp [Pencil.Free])

include hf hi hp hstr hsel he in
theorem chart_size : Fintype.card S ≤ 2^n * q^(g+2*d+r) := by
  let u : S → (↥I → K) × (↥P → K) :=
    fun s => (fun i => (f s).2 i,fun i => (f s).1 i)
  have h (b) : Fintype.card {s // u s = b} ≤ 2^n := by
    apply small_fiber A I P (fun s : {s // u s = b} => f s)
      (hf.comp Subtype.val_injective) hi hp (fun s => hstr s) (fun s => hsel s) (fun s => he s)
    · exact fun s t i => congrFun (congrArg Prod.fst (s.property.trans t.property.symm)) i
    exact fun s t i => congrFun (congrArg Prod.snd (s.property.trans t.property.symm)) i
  refine (countByFibers u _ h).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    hi,hp,← pow_add,show d+(g+d+r)=g+2*d+r by omega,mul_comm]

def Fits (p : Freq K n m) :=
  ∃ d r, I.card = d ∧ P.card = g+d+r ∧ A.stratum d r p ∧ A.selected p I ∧
    (A.block I P p).det ≠ 0

theorem assign {p : Freq K n m} (ha : A.active p) : ∃ I P, Fits A I P p := by
  obtain ⟨I,hi,hs⟩ := A.select p
  have hr := ranks (A.M p.1) (A.C p)
  rw [← Family.border,hi,Fintype.card_fin] at hr
  let r := (A.border p).rank - 2*(g+I.card)
  have h : A.stratum I.card r p := ⟨hi,by dsimp [r]; omega,ha⟩
  obtain ⟨P,hp,he⟩ := A.principal I h rfl hs
  exact ⟨I,P,_,_,rfl,hp,h,hs,he⟩

variable (a b : Freq K n m → Col K n → K) (hb : ∀ p x y, b p (x+y) = b p x + b p y)
    (R : Matrix (Fin l) (Fin n) K) (u v : Col K l)

include hf hb in
theorem chart_sum (hh : ∀ s, Fits A I P (f s)) :
    (∑ s, |A.term (f s) (a (f s)) (b (f s)) R u v|) ≤
      2^n * 2^(m+l) * (q:ℤ)^(2*(n+m)-g) := by
  cases isEmpty_or_nonempty S with
  | inl h => rw [univ_eq_empty,sum_empty]; positivity
  | inr h =>
    obtain ⟨s⟩ := h
    obtain ⟨d,r,hd,hr,hs,_⟩ := hh s
    have allS (t : S) : A.stratum d r (f t) := by
      obtain ⟨d',r',hd',hr',h',_⟩ := hh t
      obtain rfl : d' = d := by omega
      obtain rfl : r' = r := by omega
      exact h'
    have sel (t : S) : A.selected (f t) I ∧ (A.block I P (f t)).det ≠ 0 := by
      obtain ⟨_,_,_,_,_,h'⟩ := hh t
      exact h'
    have hc : (Fintype.card S : ℤ) ≤ 2^n * (q:ℤ)^(g+2*d+r) := by
      exact_mod_cast chart_size A I P f hf hd hr allS (fun t => (sel t).1) (fun t => (sel t).2)
    have hz := A.rank_bounds hs
    refine (sum_le_sum (s := univ) fun t _ =>
      A.magnitude (allS t) (a _) (b _) (hb _) R u v).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [show 2*(n+m)-g = (g+2*d+r)+(2*m+2*(n-g-d)-r) by omega,pow_add]
    ring

end TwistCompatibility.Elliptic.SharpCounts
