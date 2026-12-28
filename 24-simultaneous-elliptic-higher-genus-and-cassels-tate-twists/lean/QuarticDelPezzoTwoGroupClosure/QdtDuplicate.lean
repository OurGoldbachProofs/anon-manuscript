module
public import QuarticDelPezzoTwoGroupClosure.QdtAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {I J K : Type} [Field K] [CharP K 2] [Fintype I]

def twice (x : I → K) : Bool → I → K := fun _ => x

def repeated (q : (I → K) → J → K) (x : Bool → I → K) : J ⊕ I → K :=
  Sum.elim (q (x false)) (fun i => (x false i + x true i)^2)

omit [Fintype I] in
theorem diagonal_copy (q : (I → K) → J → K) (x : Bool → I → K) :
    (∀ j, repeated q x j = 0) ↔ x = twice (x false) ∧ ∀ j, q (x false) j = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun j => h (.inl j)⟩
    funext b i
    cases b
    · rfl
    have e : x false i + x true i = 0 := by simpa [repeated] using h (.inr i)
    exact (add_eq_zero_iff_eq_neg.mp e |>.trans (CharTwo.neg_eq _)).symm
  · rintro ⟨h,k⟩ (j|i)
    · exact k j
    have ee : x true i = x false i := congrFun (congrFun h true) i
    simp [repeated,ee,CharTwo.add_self_eq_zero]

theorem zero_sum (x : I → K) : (∑ b, ∑ i, twice x b i) = 0 := by
  simp [twice, CharTwo.two_eq_zero]

def flatten (q : (I → K) → J → K) (x : Bool × I → K) : J ⊕ I → K :=
  repeated q (Function.curry x)

theorem duplicate_test [DecidableEq I] [Fintype J] [Fintype K]
    (tr : K →+ Bit) (nt : ∃ a, tr a = 1) (q : (I → K) → J → K) :
    0 < mass tr (flatten q) ↔ 0 < mass tr q := by
  rw [mass_iff tr nt,mass_iff tr nt]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,((diagonal_copy q _).mp h).2⟩
  · rintro ⟨x,h⟩
    exact ⟨fun p => x p.2,(diagonal_copy q _).mpr ⟨rfl,h⟩⟩

variable {V : Type} [AddCommGroup V] [Module Bit V] [DecidableEq I]

theorem joint_test [Fintype K] [Fintype V]
    (P : Submodule Bit V) (s n : ℕ) (B : Pairing V) (R : I → Pairing V)
    (e : Bit →+* K) (M : V × V → Matrix I I K)
    (hs : ∀ j i l, M j i l = M j l i) (hd : ∀ j i, M j i i = e (entries R j i))
    (tr : K →+ Bit) (nt : ∃ a, tr a = 1)
    (f : Bit →+* LaurentSeries K) (N : V × V → Matrix I I (LaurentSeries K))
    (ht : ∀ j i l, N j i l = N j l i) (he : ∀ j i, N j i i = f (entries R j i)) :
    attainable P s n B R ↔ ∃ (T : Pairing V) (U : Finset I),
      Meets P s T ∧ U.card ≤ n ∧
        0 < mass tr (flatten (residual e M (target B T) U)) ∧
        perturbed f N (target B T) (param K) U := by
  rw [selector]
  refine exists_congr fun T => exists_congr fun U => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [duplicate_test tr nt,positive_test e M hs _ hd _ _ tr nt,
    laurent_test f N ht _ he]
  exact ⟨fun h => ⟨h,h⟩,fun h => h.1⟩

end Qdt
