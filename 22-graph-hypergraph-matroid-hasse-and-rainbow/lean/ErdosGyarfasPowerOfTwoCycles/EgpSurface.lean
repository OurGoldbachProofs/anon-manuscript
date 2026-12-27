import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpPentagon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} {I : Type} {G : SimpleGraph V} {n : I → ℕ}

abbrev Slots (n : I → ℕ) := Σ i, Fin (n i)

def front (v : ∀ i, Fin (n i) → V) (p : Slots n) := v p.1 p.2
def back (v : ∀ i, Fin (n i) → V) (p : Slots n) := v p.1 (next p.2)
def third (v : ∀ i, Fin (n i) → V) (p : Slots n) := v p.1 (next (next p.2))

theorem thirdEdge (v : ∀ i, Fin (n i) → V)
    (adj : ∀ i j, G.Adj (v i j) (v i (next j))) (p : Slots n) (h : n p.1 = 3) :
    G.Adj (front v p) (third v p) ∧ G.Adj (back v p) (third v p) := by
  have close {k : ℕ} (e : k = 3) : ∀ j : Fin k, next (next (next j)) = j := by
    subst k
    decide
  have a := adj p.1 (next (next p.2))
  rw [close h] at a
  exact ⟨a.symm, adj _ _⟩

def triUnit (p : Slots n) : ℕ := if n p.1 = 3 then 1 else 0

theorem faceBound [Fintype I] (v : ∀ i, Fin (n i) → V) (r : Equiv.Perm (Slots n))
    (size : ∀ i, 3 ≤ n i) (adj : ∀ i j, G.Adj (v i j) (v i (next j)))
    (reduced : ∀ i j, v i j ≠ v i (next (next j)))
    (rev : ∀ p, front v (r p) = back v p ∧ back v (r p) = front v p)
    (diff : ∀ p, n p.1 = 3 → n (r p).1 = 3 → third v p ≠ third v (r p))
    (bad : ¬ HasCycle G 4) (bad8 : ¬ HasCycle G 8) :
    4 * Fintype.card I ≤ ∑ i, n i := by
  have credit (i : I) : 12 + (∑ j : Fin (n i), triUnit (r ⟨i,j⟩)) ≤
      3*n i + ∑ j : Fin (n i), triUnit (n := n) ⟨i,j⟩ := by
    have e : (∑ j : Fin (n i), triUnit (n := n) ⟨i,j⟩) = if n i = 3 then n i else 0 := by
      by_cases h : n i = 3 <;> simp [triUnit,h]
    rw [e]
    apply faceCharge (size i) (v i) (adj i) (reduced i) _ _ _ _ bad bad8
    · intro j
      unfold triUnit
      split <;> decide
    · intro j hj
      have h : n (r ⟨i,j⟩).1 = 3 := by simpa [triUnit] using hj
      obtain ⟨a,b⟩ := thirdEdge v adj (r ⟨i,j⟩) h
      rw [(rev _).1] at a
      rw [(rev _).2] at b
      exact ⟨_,b,a⟩
    · intro h j
      let p : Slots n := ⟨i,j⟩
      have ne : n (r p).1 ≠ 3 := by
        intro ht
        obtain ⟨a,b⟩ := thirdEdge v adj p h
        obtain ⟨c,d⟩ := thirdEdge v adj (r p) ht
        rw [(rev _).1] at c
        rw [(rev _).2] at d
        exact diff p h ht (oneCommon bad (adj i j).ne a b d c)
      exact ite_eq_right ne
  have e := Equiv.sum_comp r (@triUnit I n)
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at e
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => credit i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,e] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- Oriented face boundaries with a spherical Euler count. Positions cover
the darts exactly once. Opposite triangular faces must have different apices.
Long boundaries need not be injective. -/
def SphericalFaces (G : SimpleGraph V) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (n : I → ℕ) (v : ∀ i, Fin (n i) → V)
    (d : Slots n ≃ G.Dart) (r : Equiv.Perm (Slots n)),
    (∀ i, 3 ≤ n i) ∧
    (∀ p, (d p).toProd = (front v p, back v p)) ∧
    (∀ i j, v i j ≠ v i (next (next j))) ∧
    (∀ p, d (r p) = (d p).symm) ∧
    (∀ p, n p.1 = 3 → n (r p).1 = 3 → third v p ≠ third v (r p)) ∧
    (∑ i, n i) + 4 = 2 * Fintype.card V + 2 * Fintype.card I

theorem faceDegrees [Fintype I] (d : Slots n ≃ G.Dart) :
    ∑ i, n i = ∑ x, G.degree x := by
  rw [← SimpleGraph.dart_card_eq_sum_degrees,← Fintype.card_congr d]
  simp [Slots,Fintype.card_sigma]

omit [Fintype V] [DecidableRel G.Adj] in
theorem faceEdges (v : ∀ i, Fin (n i) → V) (d : Slots n ≃ G.Dart)
    (co : ∀ p, (d p).toProd = (front v p,back v p)) :
    ∀ i j, G.Adj (v i j) (v i (next j)) := by
  intro i j
  have a := (d ⟨i,j⟩).adj
  rw [co] at a
  exact a

theorem surfaceDensity (s : SphericalFaces G) (bad : ¬ HasCycle G 4) (bad8 : ¬ HasCycle G 8) :
    (∑ x, G.degree x) + 8 ≤ 4 * Fintype.card V := by
  obtain ⟨I,fi,n,v,d,r,size,co,red,op,diff,euler⟩ := s
  have rev (p : Slots n) : front v (r p) = back v p ∧ back v (r p) = front v p := by
    have a := co (r p)
    rw [op,SimpleGraph.Dart.symm_toProd,co] at a
    exact ⟨(congrArg Prod.fst a).symm,(congrArg Prod.snd a).symm⟩
  have f := faceBound v r size (faceEdges v d co) red rev diff bad bad8
  have h := faceDegrees d
  omega

theorem surfaceFour (s : SphericalFaces G) (deg : ∀ x, 4 ≤ G.degree x) :
    HasCycle G 4 ∨ HasCycle G 8 := by
  by_contra! h
  have b := surfaceDensity s h.1 h.2
  have a := Finset.sum_le_sum (s := Finset.univ) (fun x _ => deg x)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at a
  omega

theorem surfaceBipartite (s : SphericalFaces G) (deg : ∀ x, 3 ≤ G.degree x)
    (c : V → Bool) (col : ∀ x y, G.Adj x y → c x ≠ c y) : HasCycle G 4 := by
  by_contra bad
  obtain ⟨I,fi,n,v,d,r,size,co,red,op,diff,euler⟩ := s
  have big (k : ℕ) (a : Fin k → V) (h : 3 ≤ k) (adj : ∀ j, G.Adj (a j) (a (next j)))
      (nb : ∀ j, a j ≠ a (next (next j))) : 6 ≤ k := by
    by_contra! small
    have flip (j : Fin k) := col _ _ (adj j)
    interval_cases k
    · have t : ∀ f : Fin 3 → Bool, ¬ (∀ j, f j ≠ f (next j)) := by decide
      exact t (c ∘ a) flip
    · exact bad (square (adj 0) (adj 1) (adj 2) (adj 3) (nb 0) (nb 1))
    · have t : ∀ f : Fin 5 → Bool, ¬ (∀ j, f j ≠ f (next j)) := by decide
      exact t (c ∘ a) flip
  have z := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => big (n i) (v i) (size i) (faceEdges v d co i) (red i))
  have a := Finset.sum_le_sum (s := Finset.univ) (fun x _ => deg x)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at a z
  have h := faceDegrees d
  omega

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.thirdEdge
#print axioms ErdosGyarfasPowerOfTwoCycles.faceBound
#print axioms ErdosGyarfasPowerOfTwoCycles.faceDegrees
#print axioms ErdosGyarfasPowerOfTwoCycles.faceEdges
#print axioms ErdosGyarfasPowerOfTwoCycles.surfaceDensity
#print axioms ErdosGyarfasPowerOfTwoCycles.surfaceFour
#print axioms ErdosGyarfasPowerOfTwoCycles.surfaceBipartite
