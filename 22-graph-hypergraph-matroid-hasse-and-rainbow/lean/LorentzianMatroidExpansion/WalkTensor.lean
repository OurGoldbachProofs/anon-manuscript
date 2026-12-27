module
public import LorentzianMatroidExpansion.WalkMixing
public import LorentzianMatroidExpansion.CubicDescent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {I : Type} [Fintype I] {r : ℕ} {p : Table I}

def completeMass (p : Table I) (n : ℕ) (s : Multiset I) :=
  mix p (List.replicate n 1) s

theorem completion_pos (hp : NN p) (n : ℕ) (s : Multiset I) :
    0 < completeMass p n s ↔ ∃ t : Multiset I, t.card = n ∧ 0 < p (s + t) := by
  have h : ∀ v ∈ List.replicate n (1 : Vec I), ∀ i, 0 < v i := by
    intro v hv i
    rw [(List.mem_replicate.mp hv).2]
    exact zero_lt_one
  simpa only [completeMass, List.length_replicate] using mix_support hp h s

theorem nonempty_mass (hp : NN p) (h : ∃ t : Multiset I, t.card = r ∧ 0 < p t) :
    0 < completeMass p r 0 := by simpa [completion_pos hp] using h

/-- Conditional prefixes of a symmetric tensor. For a multiaffine table
every unordered base has exactly r! equally weighted orderings. -/
def tensorLaw (hp : NN p) (h : 0 < completeMass p r 0) : Law I r where
  w s := completeMass p (r - s.length) s / completeMass p r 0
  nn s := div_nonneg (hp.mix (by
    intro v hv i
    rw [(List.mem_replicate.mp hv).2]
    exact zero_le_one) _) h.le
  perm hst := by rw [hst.length_eq, Multiset.coe_eq_coe.mpr hst]
  root := by simp [h.ne']
  balance s hs := by
    rw [← sum_div]
    congr 1
    simp only [completeMass, List.length_cons, ← Multiset.cons_coe]
    rw [show r - s.length = (r - (s.length + 1)) + 1 by omega,
      List.replicate_succ, mix_cons, deriv]
    simp

variable [DecidableEq I] (hp : Lorentzian r p) (h : 0 < completeMass p r 0)

include hp in
theorem support_minor (s : Multiset I) (hs : s.card ≤ r) :
    MConvex (r - s.card) (fun t => p (t + s)) := by
  intro a b i ha hb h1 h2 hi
  obtain ⟨j, hj, h'⟩ := hp.exch (a + s) (b + s) i
    (by simp; omega) (by simp; omega) (by simpa using h1)
    h2 (by simpa using hi)
  exact ⟨j, by simpa using hj, by simpa using h'⟩

theorem tensor_connected : (tensorLaw hp.nn h).Connected := by
  intro s hs
  apply support_connected (support_minor hp (s : Multiset I) (by simp; omega))
  intro i j
  simp only [tensorLaw, Law.graph, List.length_cons, ← Multiset.cons_coe,
    div_pos_iff_of_pos_right h, completion_pos hp.nn, Multiset.coe_card]
  constructor
  · rintro ⟨t, ht, ht'⟩
    refine ⟨t, by omega, ?_⟩
    simpa only [Multiset.cons_add, add_comm t, Multiset.cons_swap i j] using ht'
  · rintro ⟨t, ht, ht'⟩
    refine ⟨t, by omega, ?_⟩
    simpa only [Multiset.cons_add, add_comm t, Multiset.cons_swap i j] using ht'

theorem tensor_hessian : (tensorLaw hp.nn h).Hessian := by
  intro s hs f
  let G := (tensorLaw hp.nn h).graph s
  have ha : OnePos G.w := by
    have hw : G.w = fun i j => (completeMass p r 0)⁻¹ * hess p s i j := by
      funext i j
      simp only [G, Law.graph, tensorLaw, List.length_cons, ← Multiset.cons_coe,
        show r - (s.length + 1 + 1) = 0 by omega, completeMass, List.replicate_zero,
        mix_nil, hess, Multiset.cons_swap i j, div_eq_mul_inv, mul_comm]
    rw [hw]
    exact (hp.test s (by simpa using hs)).scale (inv_nonneg.mpr h.le)
  change G.cross f f * G.mass ≤ G.total f ^ 2
  rcases G.mass_nn.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact sq_nonneg _
  exact (le_div_iff₀ hz).mp (by simpa using (spectral_zero_iff G).mpr ha f)

/-- ALOV for the base law of any nonzero Lorentzian table, in particular
for a product-weighted matroid base generating polynomial. -/
theorem tensor_alov {n : ℕ} (hn : n + 1 = r)
    {f : List I → ℝ} (hf : Symmetric f) :
    let W := tensorLaw hp.nn h
    W.dot (n+1) f (W.heat f) ≤
      (1 - 1/((n : ℝ)+1)) * W.normSq (n+1) f + W.mean (n+1) f ^ 2 / ((n:ℝ)+1) :=
  (tensorLaw hp.nn h).alov hn.le (tensor_connected hp h) (tensor_hessian hp h) hf

end LorentzianMatroidExpansion.Walk
