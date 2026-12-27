module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Finset
namespace Network
variable {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K] [LinearOrder K]
  [IsStrictOrderedRing K]

def net (f : V → V → K) (x : V) := ∑ y, f x y

def Feasible (c : V → V → K) (s t : V) (f : V → V → K) : Prop :=
  (∀ i j, f i j = - f j i) ∧ (∀ i j, f i j ≤ c i j) ∧
    ∀ i, i ≠ s → i ≠ t → net f i = 0

def capacity (c : V → V → K) (S : Finset V) := ∑ x ∈ S, ∑ y ∈ Sᶜ, c x y

def Optimum (c : V → V → K) (s t : V) : Prop :=
  ∃ f S, Feasible c s t f ∧ s ∈ S ∧ t ∉ S ∧ net f s = capacity c S

variable {c f : V → V → K} {s t : V} {S : Finset V}

lemma cutIdentity (hf : Feasible c s t f) (hs : s ∈ S) (ht : t ∉ S) :
    net f s = capacity f S := by
  have hi : (∑ i ∈ S, ∑ j ∈ S, f i j) = 0 := by
    have h : (∑ i ∈ S, ∑ j ∈ S, f i j) = -∑ i ∈ S, ∑ j ∈ S, f i j := by
      nth_rw 1 [sum_comm]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => hf.1 i j
    linarith
  calc
    _ = ∑ i ∈ S, net f i := (sum_eq_single_of_mem s hs fun i hi' his =>
      hf.2.2 i his (by rintro rfl; contradiction)).symm
    _ = _ := by
      unfold net capacity
      simp_rw [← sum_add_sum_compl S (f _)]
      rw [sum_add_distrib, hi, zero_add]

theorem weakDuality (hf : Feasible c s t f) (hs : s ∈ S) (ht : t ∉ S) :
    net f s ≤ capacity c S := by
  rw [cutIdentity hf hs ht]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hf.2.1 i j

theorem optimum_iff (c : V → V → K) (s t : V) : Optimum c s t ↔
    ∃ f S, Feasible c s t f ∧ s ∈ S ∧ t ∉ S ∧ net f s = capacity c S ∧
      (∀ g, Feasible c s t g → net g s ≤ net f s) ∧
      ∀ U, s ∈ U → t ∉ U → capacity c S ≤ capacity c U := by
  constructor
  · rintro ⟨f,S,hf,hs,ht,e⟩
    exact ⟨f,S,hf,hs,ht,e,fun _ hg => e.symm ▸ weakDuality hg hs ht,
      fun _ a b => e ▸ weakDuality hf a b⟩
  · rintro ⟨f,S,hf,hs,ht,e,-⟩
    exact ⟨f,S,hf,hs,ht,e⟩

def Region (c f : V → V → K) (s : V) (δ : K) (U : Set V) : Prop :=
  ∀ x ∈ U, ∃ g : V → V → K, (∀ i j, g i j = -g j i) ∧
    (∀ i j, g i j ≤ c i j) ∧ (∀ i j, j ∉ U → g i j ≤ f i j) ∧
    ∀ i, net g i = net f i + (if s = i then δ else 0) - (if x = i then δ else 0)

lemma grow {δ : K} (hδ : 0 < δ) (gap : ∀ i j, f i j < c i j → f i j + δ ≤ c i j)
    {U : Set V} (hu : Region c f s δ U) {x y : V} (hx : x ∈ U) (hy : y ∉ U)
    (hxy : f x y < c x y) : Region c f s δ (insert y U) := by
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · obtain ⟨g, hsk, hb, hu', hn⟩ := hu x hx
    let p (i j : V) := if x = i ∧ z = j then δ else 0
    refine ⟨fun i j => g i j + p i j - p j i, ?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp only
      rw [hsk i j]
      ring
    · intro i j
      by_cases h : x = i ∧ z = j
      · obtain ⟨rfl,rfl⟩ := h
        have hne : x ≠ z := by rintro rfl; contradiction
        simp only [p, hne, and_self, ↓reduceIte, false_and, sub_zero]
        exact (add_le_add_left (hu' _ _ hy) _).trans (gap _ _ hxy)
      · exact le_trans (sub_le_self _ (by unfold p; split <;> simp [hδ.le])) (by simpa [p,h] using hb i j)
    · intro i j hj
      simp only [Set.mem_insert_iff, not_or] at hj
      exact le_trans (sub_le_self _ (by unfold p; split <;> simp [hδ.le]))
        (by simpa [p, Ne.symm hj.1] using hu' i j hj.2)
    · intro i
      have ha : (∑ j, p i j) = if x = i then δ else 0 := by
        by_cases h : x = i <;> simp [p,h]
      have hb' : (∑ j, p j i) = if z = i then δ else 0 := by
        by_cases h : z = i <;> simp [p,h]
      unfold net at hn ⊢
      rw [sum_sub_distrib, sum_add_distrib, hn i, ha, hb']
      ring
  · obtain ⟨g,a,b,d,e⟩ := hu z hz
    exact ⟨g,a,b,fun i j h => d i j (fun hj => h (Set.mem_insert_of_mem _ hj)),e⟩

theorem residualCut (hst : s ≠ t) (hf : Feasible c s t f)
    (hm : ∀ g, Feasible c s t g → net g s ≤ net f s) :
    ∃ S, s ∈ S ∧ t ∉ S ∧ net f s = capacity c S := by
  classical
  obtain ⟨δ,hδ,gap⟩ : ∃ δ : K, 0 < δ ∧ ∀ i j, f i j < c i j → f i j + δ ≤ c i j := by
    let W := (univ : Finset (V × V)).filter fun p => f p.1 p.2 < c p.1 p.2
    by_cases h : W.Nonempty
    · obtain ⟨p,hp,hmin⟩ := exists_min_image W (fun p => c p.1 p.2 - f p.1 p.2) h
      exact ⟨_,sub_pos.mpr (mem_filter.mp hp).2,fun i j hij =>
        by have := hmin (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩); dsimp at this; linarith⟩
    · exact ⟨1,one_pos,fun i j hij => (h ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hij⟩⟩).elim⟩
  let P := fun x => ∃ U, Region c f s δ U ∧ x ∈ U
  let S := univ.filter P
  have hs : s ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,{s},?_,rfl⟩
    rintro x (rfl : x = s)
    exact ⟨f,hf.1,hf.2.1,fun _ _ _ => le_rfl,fun _ => by simp⟩
  have ht : t ∉ S := by
    intro h
    obtain ⟨U,hu,ht⟩ := (mem_filter.mp h).2
    obtain ⟨g,a,b,-,d⟩ := hu t ht
    have hg := hm g ⟨a,b,fun i hi hi' => by rw [d, hf.2.2 _ hi hi']; simp [Ne.symm hi,Ne.symm hi']⟩
    rw [d] at hg
    simp [Ne.symm hst, hδ.not_ge] at hg
  refine ⟨S,hs,ht,(cutIdentity hf hs ht).trans ?_⟩
  apply sum_congr rfl
  intro i hi
  obtain ⟨U,hu,hU⟩ := (mem_filter.mp hi).2
  apply sum_congr rfl
  intro j hj
  have hn : ¬P j := fun h => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (hf.2.1 i j).eq_or_lt.resolve_right fun h =>
    hn ⟨insert j U, grow hδ gap hu hU (fun h' => hn ⟨U,hu,h'⟩) h, Set.mem_insert j U⟩

theorem maxFlowMinCut [TopologicalSpace K] [OrderTopology K] [IsTopologicalRing K]
    [CompactIccSpace K] (hc : ∀ i j, 0 ≤ c i j) (hst : s ≠ t) : Optimum c s t := by
  let A := {g | Feasible c s t g}
  have hn : A.Nonempty := ⟨fun _ _ => 0, fun _ _ => neg_zero.symm, hc, fun _ _ _ => by simp [net]⟩
  have hcl : IsClosed A := by
    simp only [A, Feasible, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ ?_)
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq ?_ ?_)) <;> (try unfold net) <;> fun_prop
  have hcp : IsCompact A := by
    apply (isCompact_Icc (a := fun i j => -c j i) (b := c)).of_isClosed_subset hcl
    intro g hg
    change Feasible c s t g at hg
    exact ⟨fun i j => by change -c j i ≤ g i j; rw [hg.1]; exact neg_le_neg (hg.2.1 _ _),hg.2.1⟩
  obtain ⟨f,hf,hm⟩ := hcp.exists_isMaxOn hn (f := fun g => net g s)
    (by apply Continuous.continuousOn; unfold net; fun_prop)
  obtain ⟨S,a,b,d⟩ := residualCut hst hf (fun _ h => hm h)
  exact ⟨f,S,hf,a,b,d⟩

theorem realFlow {c : V → V → ℝ} (hc : ∀ i j, 0 ≤ c i j) (hst : s ≠ t) :
    Optimum c s t := maxFlowMinCut hc hst

theorem integralFlow {c : V → V → ℤ} (hc : ∀ i j, 0 ≤ c i j) (hst : s ≠ t) :
    Optimum c s t := maxFlowMinCut hc hst

theorem rationalFlow {c : V → V → ℚ} (hc : ∀ i j, 0 ≤ c i j) (hst : s ≠ t) :
    Optimum c s t := by
  let d (p : V × V) := (c p.1 p.2).den
  let D : ℚ := ↑(∏ p, d p)
  have hd : 0 < D := Nat.cast_pos.mpr (prod_pos fun p _ => Rat.den_pos _)
  have he (i j : V) : ∃ z : ℤ, (z : ℚ) = D * c i j := by
    obtain ⟨a,ha⟩ := dvd_prod_of_mem d (mem_univ (i,j))
    refine ⟨(a : ℤ) * (c i j).num, ?_⟩
    unfold D
    rw [ha, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    dsimp [d]
    ring
  choose z hz using he
  have hp (i j : V) : 0 ≤ z i j := by
    have h : (0 : ℚ) ≤ z i j := (hz i j).symm ▸ mul_nonneg hd.le (hc i j)
    exact_mod_cast h
  obtain ⟨f,S,hf,a,b,h⟩ := integralFlow hp hst
  refine ⟨fun i j => (f i j : ℚ) / D,S,⟨?_,?_,?_⟩,a,b,?_⟩
  · intro i j
    dsimp
    rw [hf.1 i j, Int.cast_neg, neg_div]
  · intro i j
    apply (div_le_iff₀ hd).mpr
    rw [mul_comm, ← hz]
    exact_mod_cast hf.2.1 i j
  · intro i hi hi'
    unfold net
    rw [← sum_div, ← Int.cast_sum, show ∑ j, f i j = 0 from hf.2.2 _ hi hi']
    simp
  · unfold net capacity
    rw [← sum_div, ← Int.cast_sum, show ∑ j, f s j = _ from h]
    unfold capacity
    simp only [Int.cast_sum, hz, ← mul_sum]
    exact mul_div_cancel_left₀ _ hd.ne'

omit [DecidableEq V] in
theorem equalTerminals (hf : Feasible c s s f) : net f s = 0 := by
  have h : (∑ i, net f i) = 0 := by
    unfold net
    have hn : (∑ i, ∑ j, f i j) = -∑ i, ∑ j, f i j := by
      nth_rw 1 [sum_comm]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => hf.1 i j
    linarith
  rwa [Fintype.sum_eq_single s (fun i hi => hf.2.2 i hi hi)] at h

end Network

end StructuralGraphsAndMatroidFlow
