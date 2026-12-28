module
public import QuarticDelPezzoTwoGroupClosure.QdtPencil
public import QuarticDelPezzoTwoGroupClosure.QdtCharacters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [CharP K 2]

noncomputable def residual (e : Bit →+* K) (M : J → Matrix I I K)
    (b : J → Bit) (U : Finset I) (x : I → K) : J ⊕ I → K :=
  Sum.elim (fun j => energy (M j) x - e (b j)) (fun i => if i ∈ U then 0 else x i ^ 2)

theorem positive_test (e : Bit →+* K) (M : J → Matrix I I K)
    (hs : ∀ j i l, M j i l = M j l i) (A : J → I → Bit)
    (hd : ∀ j i, M j i i = e (A j i)) (b : J → Bit) (U : Finset I)
    (tr : K →+ Bit) (nt : ∃ a, tr a = 1) :
    0 < mass tr (residual e M b U) ↔
    ∃ x, (∀ i, i ∉ U → x i = 0) ∧ line A x = b := by
  rw [mass_iff tr nt]
  refine Iff.trans ?_ (transfer e M hs A hd b (U : Set I))
  apply exists_congr
  intro x
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun j => sub_eq_zero.mp (h (.inl j))⟩
    have hi' : i ∉ U := hi
    simpa [residual,hi'] using h (.inr i)
  · rintro ⟨h,k⟩ (j|i)
    · exact sub_eq_zero.mpr (k j)
    · by_cases a : i ∈ U
      · simp [residual,a]
      · simp [residual,a,h i a]

end Qdt
