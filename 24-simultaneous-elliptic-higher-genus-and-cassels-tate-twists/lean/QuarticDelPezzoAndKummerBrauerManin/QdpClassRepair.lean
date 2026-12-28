module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSparse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {V : Type} [AddCommGroup V]

def evenClass (v : V) : Prop := ∃ x, v = x+x

theorem single_blocked {v : V} (h : ¬ evenClass v) : ¬ ∃ a, v + (a+a) = 0 := by
  rintro ⟨a,ha⟩
  apply h
  exact ⟨-a,by rw [← neg_add]; exact eq_neg_of_add_eq_zero_left ha⟩

theorem same_class_repair {v w : V} (hv : evenClass (v-w)) : evenClass (v+w) := by
  obtain ⟨a,ha⟩ := hv
  refine ⟨a+w,?_⟩
  rw [sub_eq_iff_eq_add.mp ha]
  abel

variable {I : Type} [Fintype I] [Module Bit V]

omit [Fintype I] in
theorem common_obstruction (v : I → V) (b : V) (f : Module.Dual Bit V)
    (h : ∀ i, f (v i) = 0) (hb : f b ≠ 0) :
    ∀ s : Finset I, ∑ i ∈ s, v i ≠ b := by
  intro s e
  apply hb
  rw [← e,map_sum]
  exact Finset.sum_eq_zero fun i _ => h i

theorem compatible_primes [Module.Finite Bit V] (v : I → V) (b : V)
    (h : ∀ f : Module.Dual Bit V, (∀ i, f (v i) = 0) → f b = 0) :
    ∃ s : Finset I, s.card ≤ Module.finrank Bit V ∧ ∑ i ∈ s, v i = b := by
  rcases obstruction_or_support v b with ⟨f,hf,hn⟩|hs
  · exact (hn (h f hf)).elim
  · exact hs

end Qdp
