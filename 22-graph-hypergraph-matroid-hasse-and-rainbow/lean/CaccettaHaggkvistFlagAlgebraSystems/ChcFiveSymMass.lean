import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

variable {V : Type}

abbrev Function5 (V : Type) := V → V → V → V → V → ℤ

def total (t : Finset V) (g : Function5 V) : ℤ :=
  ∑ x ∈ t, ∑ y ∈ t, ∑ z ∈ t, ∑ w ∈ t, ∑ u ∈ t, g x y z w u

noncomputable def value (s : Score) (A : V → V → Prop) (x y z w u : V) : ℤ :=
  s (mark A x y) (mark A x z) (mark A x w) (mark A x u)
    (mark A y z) (mark A y w) (mark A y u) (mark A z w) (mark A z u) (mark A w u)

theorem total_neg {t : Finset V} (hne : t.Nonempty) (g : Function5 V)
    (h : ∀ x y z w u, g x y z w u < 0) : total t g < 0 := by
  have step (f : V → ℤ) (hf : ∀ x, f x < 0) : ∑ x ∈ t, f x < 0 := by
    have he := Finset.sum_lt_sum_of_nonempty (f := f) (g := fun _ => (0 : ℤ))
      hne (fun x _ => hf x)
    simpa using he
  exact step _ fun x => step _ fun y => step _ fun z => step _ fun w => step _ (h x y z w)

theorem total_add (t : Finset V) (f g : Function5 V) :
    total t (fun x y z w u => f x y z w u + g x y z w u) = total t f + total t g := by
  simp only [total, Finset.sum_add_distrib]

theorem swap0 (t : Finset V) (g : Function5 V) :
    total t (fun x y z w u => g y x z w u) = total t g := by
  unfold total
  rw [Finset.sum_comm]

theorem swap1 (t : Finset V) (g : Function5 V) :
    total t (fun x y z w u => g x z y w u) = total t g := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

theorem swap2 (t : Finset V) (g : Function5 V) :
    total t (fun x y z w u => g x y w z u) = total t g := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

theorem swap3 (t : Finset V) (g : Function5 V) :
    total t (fun x y z w u => g x y z u w) = total t g := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]

/-- Relabel the five draws with multiplicity, even when two draws coincide. -/
def labels (g : Function5 V) (x y z w u : V) : ℤ :=
    ((((((g x y z w u +
    (g x y z u w +
    g x y w z u)) +
    ((g x y w u z +
    g x y u z w) +
    (g x y u w z +
    g x z y w u))) +
    (((g x z y u w +
    g x z w y u) +
    (g x z w u y +
    g x z u y w)) +
    ((g x z u w y +
    g x w y z u) +
    (g x w y u z +
    g x w z y u)))) +
    (((g x w z u y +
    (g x w u y z +
    g x w u z y)) +
    ((g x u y z w +
    g x u y w z) +
    (g x u z y w +
    g x u z w y))) +
    (((g x u w y z +
    g x u w z y) +
    (g y x z w u +
    g y x z u w)) +
    ((g y x w z u +
    g y x w u z) +
    (g y x u z w +
    g y x u w z))))) +
    ((((g y z x w u +
    (g y z x u w +
    g y z w x u)) +
    ((g y z w u x +
    g y z u x w) +
    (g y z u w x +
    g y w x z u))) +
    (((g y w x u z +
    g y w z x u) +
    (g y w z u x +
    g y w u x z)) +
    ((g y w u z x +
    g y u x z w) +
    (g y u x w z +
    g y u z x w)))) +
    (((g y u z w x +
    (g y u w x z +
    g y u w z x)) +
    ((g z x y w u +
    g z x y u w) +
    (g z x w y u +
    g z x w u y))) +
    (((g z x u y w +
    g z x u w y) +
    (g z y x w u +
    g z y x u w)) +
    ((g z y w x u +
    g z y w u x) +
    (g z y u x w +
    g z y u w x)))))) +
    (((((g z w x y u +
    (g z w x u y +
    g z w y x u)) +
    ((g z w y u x +
    g z w u x y) +
    (g z w u y x +
    g z u x y w))) +
    (((g z u x w y +
    g z u y x w) +
    (g z u y w x +
    g z u w x y)) +
    ((g z u w y x +
    g w x y z u) +
    (g w x y u z +
    g w x z y u)))) +
    (((g w x z u y +
    (g w x u y z +
    g w x u z y)) +
    ((g w y x z u +
    g w y x u z) +
    (g w y z x u +
    g w y z u x))) +
    (((g w y u x z +
    g w y u z x) +
    (g w z x y u +
    g w z x u y)) +
    ((g w z y x u +
    g w z y u x) +
    (g w z u x y +
    g w z u y x))))) +
    ((((g w u x y z +
    (g w u x z y +
    g w u y x z)) +
    ((g w u y z x +
    g w u z x y) +
    (g w u z y x +
    g u x y z w))) +
    (((g u x y w z +
    g u x z y w) +
    (g u x z w y +
    g u x w y z)) +
    ((g u x w z y +
    g u y x z w) +
    (g u y x w z +
    g u y z x w)))) +
    (((g u y z w x +
    (g u y w x z +
    g u y w z x)) +
    ((g u z x y w +
    g u z x w y) +
    (g u z y x w +
    g u z y w x))) +
    (((g u z w x y +
    g u z w y x) +
    (g u w x y z +
    g u w x z y)) +
    ((g u w y x z +
    g u w y z x) +
    (g u w z x y +
    g u w z y x)))))))


set_option maxHeartbeats 1200000 in
theorem labels_orbit {A : V → V → Prop} (ho : Oriented A) (s : Score) (x y z w u : V) :
    labels (value s A) x y z w u =
      orbit s (mark A x y) (mark A x z) (mark A x w) (mark A x u)
        (mark A y z) (mark A y w) (mark A y u) (mark A z w) (mark A z u) (mark A w u) := by
  simp only [labels, value, orbit,
    ← mark_rev ho x y, ← mark_rev ho x z, ← mark_rev ho x w,
    ← mark_rev ho x u, ← mark_rev ho y z, ← mark_rev ho y w,
    ← mark_rev ho y u, ← mark_rev ho z w, ← mark_rev ho z u,
    ← mark_rev ho w u]

end Chc.Five
