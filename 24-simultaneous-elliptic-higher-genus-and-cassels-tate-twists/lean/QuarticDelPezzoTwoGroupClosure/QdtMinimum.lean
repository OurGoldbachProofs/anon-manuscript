module
public import QuarticDelPezzoTwoGroupClosure.QdtPinned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem thin_rows (S : Submodule K V) (r : List (V →ₗ[K] K)) (d : ℕ)
    (hit : Module.finrank K (impose S r) ≤ d) :
    ∃ u : List (V →ₗ[K] K), u ⊆ r ∧ Module.finrank K (impose S u) ≤ d ∧
      u.length = Module.finrank K S - d := by
  induction r generalizing S with
  | nil =>
    change Module.finrank K S ≤ d at hit
    exact ⟨[],List.Subset.refl _,hit,(Nat.sub_eq_zero_of_le hit).symm⟩
  | cons a r ih =>
    by_cases done : Module.finrank K S ≤ d
    · exact ⟨[],List.nil_subset _,done,(Nat.sub_eq_zero_of_le done).symm⟩
    change Module.finrank K (impose (cut S a) r) ≤ d at hit
    by_cases he : cut S a = S
    · rw [he] at hit
      obtain ⟨u,hu,k,c⟩ := ih S hit
      exact ⟨u,fun _ h => List.mem_cons_of_mem _ (hu h),k,c⟩
    obtain ⟨u,hu,k,c⟩ := ih _ hit
    have lt := Submodule.finrank_lt_finrank_of_lt
      (show cut S a < S from lt_of_le_of_ne inf_le_left he)
    have cost := single_cost S a
    exact ⟨a::u,List.cons_subset_cons _ hu,k,by rw [List.length_cons]; omega⟩

/-- Exact optimum for individual appended scalar tests. -/
theorem budget_iff (S P : Submodule K V) (r : List (V →ₗ[K] K))
    (hp : P ≤ S) (safe : ∀ a ∈ r, P ≤ a.ker) (s n : ℕ) :
    (∃ u : List (V →ₗ[K] K), u ⊆ r ∧ u.length ≤ n ∧ P ≤ impose S u ∧
        Module.finrank K (impose S u) ≤ Module.finrank K P + s) ↔
    Module.finrank K (impose S r) ≤ Module.finrank K P + s ∧
      Module.finrank K S - (Module.finrank K P + s) ≤ n := by
  constructor
  · rintro ⟨u,hu,hn,_,hd⟩
    have h : impose S r ≤ impose S u := by
      intro x hx
      rw [impose_mem] at hx ⊢
      exact ⟨hx.1,fun a ha => hx.2 a (hu ha)⟩
    have := lower_cost S u
    exact ⟨(Submodule.finrank_mono h).trans hd,by omega⟩
  · rintro ⟨h,k⟩
    obtain ⟨u,hu,c,d⟩ := thin_rows S r _ h
    refine ⟨u,hu,d ▸ k,?_,c⟩
    intro x hx
    exact (impose_mem _ _ _).mpr ⟨hp hx,fun a ha => safe a (hu ha) hx⟩

end Qdt
