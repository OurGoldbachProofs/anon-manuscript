import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewAlternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {R V : Type} [CommRing R] (A : Matrix V V R)

/-- The diagonal condition is retained even in characteristic two. -/
def Alternating : Prop := (∀ x, A x x = 0) ∧ ∀ x y, A y x = - A x y

def reduce (a b : V) : Matrix V V R :=
  Matrix.of fun x y => A a b * A x y - (A a x * A b y - A b x * A a y)

theorem reduce_alt (h : Alternating A) (a b : V) : Alternating (reduce A a b) := by
  constructor
  · intro x
    simp only [reduce, Matrix.of_apply, h.1]
    ring
  · intro x y
    simp only [reduce, Matrix.of_apply]
    rw [h.2 x y]
    ring

theorem reduce_support [DecidableEq V] (h : Alternating A) (s : Finset V)
    (hs : ∀ x ∉ s, ∀ y, A x y = 0) (a b : V) :
    ∀ x ∉ (s.erase a).erase b, ∀ y, reduce A a b x y = 0 := by
  intro x hx y
  rw [reduce, Matrix.of_apply]
  by_cases ha : x = a
  · subst x
    rw [h.1, h.2 a b]
    ring
  by_cases hb : x = b
  · subst x
    rw [h.1]
    ring
  have ho : x ∉ s := fun h' => hx (Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨ha,h'⟩⟩)
  rw [hs x ho, h.2 x a, h.2 x b, hs x ho, hs x ho]
  ring

variable [IsDomain R]

theorem decompose (h : Alternating A) (m : ℕ) (s : Finset V)
    (hs : ∀ x ∉ s, ∀ y, A x y = 0) (hc : s.card ≤ 2 * m) :
    ∃ (k : R) (X Y : Fin m → V → R), k ≠ 0 ∧
      ∀ x y, k * A x y = ∑ i, (X i x * Y i y - Y i x * X i y) := by
  classical
  induction m generalizing A s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨1,0,0,one_ne_zero,fun x y => ?_⟩
    simp [hs x (by simp [he])]
  | succ m ih =>
    by_cases hz : ∀ a b, A a b = 0
    · exact ⟨1,0,0,one_ne_zero,fun x y => by simp [hz]⟩
    push Not at hz
    obtain ⟨a,b,hab⟩ := hz
    have hne : b ≠ a := by rintro rfl; exact hab (h.1 _)
    have ha : a ∈ s := by by_contra hn; exact hab (hs a hn b)
    have hb : b ∈ s.erase a := by
      refine Finset.mem_erase.mpr ⟨hne,?_⟩
      by_contra hn
      exact hab (by rw [h.2 b a, hs b hn, neg_zero])
    have hc' : ((s.erase a).erase b).card ≤ 2 * m := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨k,X,Y,hk,he⟩ := ih _ (reduce_alt A h a b) _ (reduce_support A h s hs a b) hc'
    refine ⟨k * A a b, Fin.cons (α := fun _ => V → R) (fun z => k * A a z) X,
      Fin.cons (α := fun _ => V → R) (fun z => A b z) Y, mul_ne_zero hk hab, fun x y => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← he x y, reduce, Matrix.of_apply]
    ring

end Lec.Skew

