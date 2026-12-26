import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.ClusterRank
variable {n : ℕ} (N : Vec n →ₗ[F] Vec n) (E : Set (Vec n))

/-- A killed even cluster is orthogonal to every available valuation. -/
lemma obstruction (e : Vec n) (he : e ∈ E) (hne : e ≠ 0) (h : N e = 0)
    (hn : Even n) (adj : ∀ x y, weil x (N y) = weil (N x) y)
    (iso : ∀ u ∈ E, ∀ v ∈ E, weil u v = 0) :
    ¬ ∀ y, ∃ x z, z ∈ Submodule.span F E ∧ y = N x + z := by
  intro full
  have annihilate (z : Vec n) (hz : z ∈ Submodule.span F E) : weil z e = 0 := by
    induction hz using Submodule.span_induction with
    | mem u hu => exact iso u hu e he
    | zero => simp [weil,wt]
    | add u v _ _ hu hv => rw [left_add,hu,hv,zero_add]
    | smul t u _ hu =>
      rcases (by decide : ∀ a : F, a=0 ∨ a=1) t with rfl|rfl
      · simp [weil,wt]
      · simpa
  apply hne
  apply nondegenerate hn
  intro y
  obtain ⟨x,z,hz,rfl⟩ := full y
  rw [symmetric,left_add,← adj,h,annihilate z hz]
  simp [weil,wt]

theorem full_iff (hn : Even n) (adj : ∀ x y, weil x (N y) = weil (N x) y)
    (iso : ∀ u ∈ E, ∀ v ∈ E, weil u v = 0)
    (eig : ∀ e ∈ E, N e = 0 ∨ N e = e) :
    (∀ y, ∃ x z, z ∈ Submodule.span F E ∧ y = N x + z) ↔ Function.Bijective N := by
  constructor
  · intro full
    have incl : Submodule.span F E ≤ LinearMap.range N := by
      apply Submodule.span_le.mpr
      intro e he
      refine ⟨e,?_⟩
      rcases eig e he with h|h
      · by_contra h'
        have nz : e ≠ 0 := fun u => h' (h.trans u.symm)
        exact obstruction N E e he nz h hn adj iso full
      · exact h
    apply Finite.surjective_iff_bijective.mp
    intro y
    obtain ⟨x,z,hz,rfl⟩ := full y
    obtain ⟨t,rfl⟩ := incl hz
    exact ⟨x+t,map_add N x t⟩
  · intro b y
    obtain ⟨x,rfl⟩ := b.2 y
    exact ⟨x,0,Submodule.zero_mem _,(add_zero _).symm⟩

/-- Each new odd cluster edge of even depth contributes a fourth power
to the product of differences at any one of its leaves. -/
lemma fourth_power (m d : ℕ) (h : Odd m) (k : Even d) (x : ℤ) :
    ∃ t : ℕ, x^((m-1)*d) = (x^t)^4 := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  refine ⟨a*b,?_⟩
  rw [Nat.add_sub_cancel,← pow_mul]
  congr 1
  ring

lemma odd_residue (x : ℤ) (h : x%2=1) : x^4%16=1 := by
  have H : x^4%16 = (x%16)^4%16 := ((Int.mod_modEq x 16).symm.pow 4)
  rw [H]
  have t : ∀ a : Fin 8, (2*(a.val:ℤ)+1)^4%16=1 := by decide
  let a : Fin 8 := ⟨(x%16).toNat/2,by omega⟩
  rw [show x%16=2*(a.val:ℤ)+1 by unfold a; simp only; omega]
  exact t a

end SelmerDescent.ClusterRank
