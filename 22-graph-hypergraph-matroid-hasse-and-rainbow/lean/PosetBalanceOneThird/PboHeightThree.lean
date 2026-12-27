import PosetBalanceOneThird.PboPrefixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- All letters which can precede x form a chain, apart from x itself. -/
def oneBranch (s : Finset α) (x : α) : Prop :=
  ∀ a ∈ s, a ≠ x → ¬ x < a → ∀ b ∈ s, b ≠ x → ¬ x < b → a = b ∨ a < b ∨ b < a

variable {s : Finset α} {x y : α}

theorem branch_tail (h : oneBranch s x) (a : α) : oneBranch (s.erase a) x := by
  intro b hb e g c hc
  exact h b (Finset.mem_of_mem_erase hb) e g c (Finset.mem_of_mem_erase hc)

theorem branch_pair (hx : x ∈ starts s) (h : oneBranch s x)
    (hw : ways (s.erase x) < ways s) :
    ∃ y, x ≠ y ∧ starts s = {x,y} := by
  have mx := starts_sub s hx
  have hn : ((starts s).erase x).Nonempty := by
    by_contra he
    rw [ways_sum ⟨_,mx⟩,← Finset.add_sum_erase _ _ hx,
      Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty,add_zero] at hw
    exact hw.false
  obtain ⟨y,hy⟩ := hn
  obtain ⟨ey,my⟩ := Finset.mem_erase.mp hy
  obtain ⟨sy,py⟩ := starts_mem.mp my
  refine ⟨y,ey.symm,?_⟩
  ext a
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro ha
    by_cases e : a = x
    · exact Or.inl e
    obtain ⟨sa,pa⟩ := starts_mem.mp ha
    exact Or.inr ((h a sa e (pa x mx) y sy ey (py x mx)).resolve_right
      (not_or.mpr ⟨py _ sa,pa _ sy⟩))
  rintro (rfl|rfl) <;> assumption

/-- The comparison counts of x intersect every interval of the indicated length.
No enumeration of the part above x is needed. -/
theorem branch_mesh (hx : x ∈ starts s) (h : oneBranch s x)
    (k : ℕ) (hk : 0 < k) (he : k + ways (s.erase x) ≤ ways s) :
    ∃ y ∈ s, x ≠ y ∧ k ≤ votes s x y ∧ votes s x y < k + ways (s.erase x) := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    obtain ⟨y,xy,hp⟩ := branch_pair hx h (by omega)
    have hy : y ∈ starts s := by simp [hp]
    have sy := starts_sub s hy
    by_cases ht : k ≤ ways (s.erase x)
    · exact ⟨y,sy,xy,by rw [two_vote hp xy]; omega,by rw [two_vote hp xy]; omega⟩
    have ha := first_le (starts_erase hy xy.symm)
    rw [Finset.erase_right_comm] at ha
    have hw := ways_sum (s := s) ⟨_,sy⟩
    rw [hp,Finset.sum_pair xy] at hw
    obtain ⟨z,hz,xz,hl,hu⟩ := ih _ (Finset.erase_ssubset sy)
      (starts_erase hx xy) (branch_tail h y) (k - ways (s.erase x)) (by omega) (by omega)
    obtain ⟨zy,sz⟩ := Finset.mem_erase.mp hz
    have hv : votes s x z = ways (s.erase x) + votes (s.erase y) x z := by
      rw [votes_sum ⟨_,sy⟩ xz,hp,Finset.sum_pair xy]
      simp [xy.symm,zy.symm]
    exact ⟨z,sz,xz,by omega,by omega⟩

theorem branch_low (hx : x ∈ starts s) (h : oneBranch s x)
    (hw : 3 * ways (s.erase x) < ways s) : reaches s 3 := by
  obtain ⟨y,hy,xy,hl,hu⟩ := branch_mesh hx h ((ways s + 2) / 3) (by omega) (by omega)
  exact balanced_by_vote (starts_sub _ hx) hy xy (by omega) (by omega)

/-- Two initial chains can feed an arbitrary common upper part.
The comparisons with that part need not be uniform along the chains. -/
theorem two_branches (hx : x ∈ starts s) (hy : y ∈ starts s) (xy : x ≠ y)
    (h : oneBranch s x) (g : oneBranch s y) : reaches s 3 := by
  by_cases he : 3 * ways (s.erase x) < ways s
  · exact branch_low hx h he
  by_cases hf : 3 * ways (s.erase y) < ways s
  · exact branch_low hy g hf
  refine ⟨x,starts_sub _ hx,y,starts_sub _ hy,xy,?_⟩
  have a := first_vote hx xy
  have b := first_vote hy xy.symm
  change ways s ≤ 3 * min (votes s x y) (votes s y x)
  omega

end
end PosetBalanceOneThird
