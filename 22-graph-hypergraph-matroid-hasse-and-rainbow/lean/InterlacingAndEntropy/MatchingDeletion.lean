module
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- Unordered pairs of adjacent vertices, with no common endpoints. -/
def matchings (S : Finset V) : Finset (Finset (Finset V)) := by
  classical
  exact S.powerset.powerset.filter fun M =>
    (∀ e ∈ M, ∃ u v, G.Adj u v ∧ e = {u,v}) ∧
    (M : Set (Finset V)).PairwiseDisjoint id

variable {G} {S : Finset V} {M : Finset (Finset V)} {u v : V}

theorem mem_matchings : M ∈ matchings G S ↔
    (∀ e ∈ M, e ⊆ S) ∧ (∀ e ∈ M, ∃ a b, G.Adj a b ∧ e = {a,b}) ∧
      (M : Set (Finset V)).PairwiseDisjoint id := by
  classical
  simp [matchings, subset_iff]

theorem size_le (h : M ∈ matchings G S) : 2 * M.card ≤ S.card := by
  obtain ⟨hS, he, hd⟩ := mem_matchings.mp h
  have hw : M.biUnion id ⊆ S := fun x hx => by
    obtain ⟨e, he', hx'⟩ := mem_biUnion.mp hx
    exact hS e he' hx'
  have hz : ∀ e ∈ M, e.card = 2 := by
    intro e he'
    obtain ⟨a,b,hab,rfl⟩ := he e he'
    simp [hab.ne]
  have hh := card_le_card hw
  rw [card_biUnion hd] at hh
  simp only [id_eq] at hh
  rw [ sum_congr rfl hz] at hh
  simpa [mul_comm] using hh

theorem mem_erase : M ∈ matchings G (S.erase v) ↔
    M ∈ matchings G S ∧ ∀ e ∈ M, v ∉ e := by
  rw [mem_matchings, mem_matchings]
  constructor
  · rintro ⟨hs, hx⟩
    exact ⟨⟨fun e he => (hs e he).trans (erase_subset _ _), hx⟩,
      fun e he hv => notMem_erase v S (hs e he hv)⟩
  · rintro ⟨⟨hs, hx⟩, hv⟩
    refine ⟨?_, hx⟩
    intro e he x hx'
    exact Finset.mem_erase.mpr ⟨fun eq => hv e he (eq ▸ hx'), hs e he hx'⟩

theorem extend (h : M ∈ matchings G ((S.erase v).erase u))
    (hv : v ∈ S) (hu : u ∈ S) (ha : G.Adj v u) :
    insert {v,u} M ∈ matchings G S := by
  obtain ⟨⟨hM, hv'⟩, hu'⟩ := mem_erase.mp h |>.imp_left mem_erase.mp
  obtain ⟨hs, he, hd⟩ := mem_matchings.mp hM
  have hx : ∀ e ∈ M, Disjoint ({v,u} : Finset V) e := by
    intro e he'
    simp [disjoint_insert_left, hv' e he', hu' e he']
  refine mem_matchings.mpr ⟨?_, ?_, ?_⟩
  · intro e h'
    rcases mem_insert.mp h' with rfl | hm
    · exact insert_subset hv (singleton_subset_iff.mpr hu)
    exact hs e hm
  · intro e h'
    rcases mem_insert.mp h' with rfl | hm
    · exact ⟨_, _, ha, rfl⟩
    exact he e hm
  · intro a ha' b hb' hab
    rcases mem_insert.mp ha' with rfl | h₁ <;> rcases mem_insert.mp hb' with rfl | h₂
    · exact False.elim (hab rfl)
    · exact hx b h₂
    · exact (hx a h₁).symm
    · exact hd h₁ h₂ hab

theorem shrink (h : M ∈ matchings G S) (he : ({v,u} : Finset V) ∈ M) :
    M.erase {v,u} ∈ matchings G ((S.erase v).erase u) := by
  obtain ⟨hs, hp, hd⟩ := mem_matchings.mp h
  have hx : ∀ a ∈ M.erase {v,u}, Disjoint a ({v,u} : Finset V) :=
    fun _ ha => hd (Finset.mem_erase.mp ha).2 he (Finset.mem_erase.mp ha).1
  rw [mem_erase, mem_erase, mem_matchings]
  exact ⟨⟨⟨fun a ha => hs a (mem_of_mem_erase ha),
      fun a ha => hp a (mem_of_mem_erase ha),
      fun _ ha _ hb => hd (mem_of_mem_erase ha) (mem_of_mem_erase hb)⟩,
    fun a ha hv => disjoint_left.mp (hx a ha) hv (by simp)⟩,
    fun a ha hu => disjoint_left.mp (hx a ha) hu (by simp)⟩

variable (G)

def nbr (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (G.Adj v)

omit [DecidableEq V] in
theorem mem_nbr : u ∈ nbr G S v ↔ u ∈ S ∧ G.Adj v u := by
  classical
  exact mem_filter

variable {R : Type} [CommRing R]

def term (z : R) (n k : ℕ) := (-1 : R)^k * z^(n - 2*k)

/-- Evaluation in any commutative ring. -/
def value (S : Finset V) (z : R) := ∑ M ∈ matchings G S, term z S.card M.card

def count (S : Finset V) (k : ℕ) := #{M ∈ matchings G S | M.card = k}

theorem expansion (S : Finset V) (z : R) :
    value G S z = ∑ k ∈ range (S.card / 2 + 1), (count G S k : R) * term z S.card k := by
  have hm : ∀ M ∈ matchings G S, M.card ∈ range (S.card / 2 + 1) := by
    intro M hM
    rw [mem_range]
    have := size_le hM
    omega
  unfold value
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (g := fun _ => term z S.card k)
    (fun M hM => congrArg _ (mem_filter.mp hM).2), sum_const, nsmul_eq_mul]
  rfl

theorem deletion (hv : v ∈ S) (z : R) :
    value G S z = z * value G (S.erase v) z -
      ∑ u ∈ nbr G S v, value G ((S.erase v).erase u) z := by
  classical
  let free := fun M : Finset (Finset V) => ∀ e ∈ M, v ∉ e
  have hfree : (matchings G S).filter free = matchings G (S.erase v) := by
    ext M
    exact mem_filter.trans mem_erase.symm
  unfold value
  rw [← sum_filter_add_sum_filter_not _ free, hfree, sub_eq_add_neg, mul_sum,
    ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro M hm
    have hz : S.card - 2*M.card = (S.erase v).card - 2*M.card + 1 := by
      have := size_le hm
      have := card_erase_add_one hv
      omega
    rw [term, hz, pow_succ, term]
    ring
  · simp_rw [← sum_neg_distrib]
    symm
    rw [sum_sigma']
    apply sum_bij (fun p _ => insert {v,p.1} p.2)
    · rintro ⟨u,M⟩ h
      obtain ⟨hu,hM⟩ := mem_sigma.mp h
      obtain ⟨hs,ha⟩ := (mem_nbr G).mp hu
      exact mem_filter.mpr ⟨extend hM hv hs ha,
        fun hf => hf {v,u} (mem_insert_self ..) (mem_insert_self ..)⟩
    · rintro ⟨u,M⟩ h₁ ⟨w,N⟩ h₂ he
      obtain ⟨hu,hM⟩ := mem_sigma.mp h₁
      obtain ⟨hw,hN⟩ := mem_sigma.mp h₂
      change insert {v,u} M = insert {v,w} N at he
      have hu' : u ≠ v := ((mem_nbr G).mp hu).2.ne.symm
      have hj : ({v,u} : Finset V) ∈ insert {v,w} N := he ▸ mem_insert_self ..
      have hEq : u = w := by
        rcases mem_insert.mp hj with eq|hm
        · have ht : u ∈ ({v,w} : Finset V) := eq ▸ by simp
          simpa [hu'] using ht
        exact False.elim ((mem_erase.mp (mem_erase.mp hN).1).2 _ hm (mem_insert_self ..))
      subst w
      have h₃ : ({v,u} : Finset V) ∉ M := fun hm =>
        (mem_erase.mp (mem_erase.mp hM).1).2 _ hm (mem_insert_self ..)
      have h₄ : ({v,u} : Finset V) ∉ N := fun hm =>
        (mem_erase.mp (mem_erase.mp hN).1).2 _ hm (mem_insert_self ..)
      have H := congrArg (fun T => Finset.erase T ({v,u} : Finset V)) he
      simp only [erase_insert h₃, erase_insert h₄] at H
      subst N
      rfl
    · intro M h
      obtain ⟨hM,hf⟩ := mem_filter.mp h
      unfold free at hf
      push Not at hf
      obtain ⟨e,he,hev⟩ := hf
      obtain ⟨hs,hp,_⟩ := mem_matchings.mp hM
      obtain ⟨a,b,hab,rfl⟩ := hp e he
      obtain ⟨u,ha,hem⟩ : ∃ u, G.Adj v u ∧ ({v,u} : Finset V) ∈ M := by
        simp only [mem_insert, mem_singleton] at hev
        rcases hev with rfl|rfl
        · exact ⟨b,hab,he⟩
        exact ⟨a,hab.symm, by rwa [pair_comm]⟩
      have hu : u ∈ S := hs _ hem (by simp)
      exact ⟨⟨u,M.erase {v,u}⟩, mem_sigma.mpr
        ⟨(mem_nbr G).mpr ⟨hu,ha⟩, shrink hM hem⟩, insert_erase hem⟩
    · rintro ⟨u,M⟩ h
      obtain ⟨hu,hM⟩ := mem_sigma.mp h
      have h₃ : ({v,u} : Finset V) ∉ M := fun hm =>
        (mem_erase.mp (mem_erase.mp hM).1).2 _ hm (mem_insert_self ..)
      obtain ⟨hs,ha⟩ := (mem_nbr G).mp hu
      have hz : S.card - 2*(M.card+1) = ((S.erase v).erase u).card - 2*M.card := by
        have hh₁ := card_erase_add_one hv
        have hh₂ := card_erase_add_one (a := u) (s := S.erase v) (Finset.mem_erase.mpr ⟨ha.ne.symm, hs⟩)
        omega
      dsimp only
      rw [card_insert_of_notMem h₃, term, term, hz, pow_succ]
      ring

def poly (S : Finset V) : Polynomial R := value G S Polynomial.X

theorem poly_deletion (hv : v ∈ S) :
    poly (R := R) G S = Polynomial.X * poly G (S.erase v) -
      ∑ u ∈ nbr G S v, poly G ((S.erase v).erase u) := deletion G hv _

@[simp] theorem value_empty (z : R) : value G ∅ z = 1 := by
  have hs : matchings G ∅ = {∅} := by
    ext M
    rw [mem_matchings, mem_singleton]
    constructor
    · rintro ⟨hs, hp, _⟩
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨a,b,_,rfl⟩ := hp e he
      exact notMem_empty a (hs _ he (mem_insert_self ..))
    · rintro rfl
      simp
  simp [value, hs, term]
end InterlacingAndEntropy.Matching
