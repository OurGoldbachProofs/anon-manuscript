import PosetBalanceOneThird.PboPrefixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- Any successor of x also needs at least one of the two other letters. -/
def guarded (s : Finset α) (x y z : α) : Prop :=
  ∀ a ∈ s, x < a → y < a ∨ z < a

variable {s : Finset α} {x y z : α}

theorem guarded_tail (h : guarded s x y z) (a : α) : guarded (s.erase a) x y z :=
  fun t ht => h t (Finset.mem_of_mem_erase ht)

theorem start_after (hy : y ∈ starts s) (hz : z ∈ starts s)
    (xy : x ≠ y) (xz : x ≠ z) (h : guarded s x y z) :
    starts (s.erase x) = (starts s).erase x := by
  ext a
  rw [Finset.mem_erase]
  constructor
  · intro ha
    obtain ⟨hm,hp⟩ := starts_mem.mp ha
    obtain ⟨he,hb⟩ := Finset.mem_erase.mp hm
    refine ⟨he,starts_mem.mpr ⟨hb,?_⟩⟩
    intro t ht hta
    by_cases e : t = x
    · subst t
      rcases h _ hb hta with h'|h'
      · exact hp _ (Finset.mem_erase.mpr ⟨xy.symm,starts_sub s hy⟩) h'
      exact hp _ (Finset.mem_erase.mpr ⟨xz.symm,starts_sub s hz⟩) h'
    exact hp _ (Finset.mem_erase.mpr ⟨e,ht⟩) hta
  exact fun ha => starts_erase ha.2 ha.1

theorem second_mass (hx : x ∈ starts s) (hy : y ∈ starts s) (hz : z ∈ starts s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (h : guarded s x y z) :
    votes (s.erase x) y z ≤ ways (s.erase y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have mx := starts_sub s hx
    have my := starts_sub s hy
    have vy : y ∈ (starts s).erase x := Finset.mem_erase.mpr ⟨xy.symm,hy⟩
    have vx : x ∈ (starts s).erase y := Finset.mem_erase.mpr ⟨xy,hx⟩
    rw [votes_sum ⟨y,Finset.mem_erase.mpr ⟨xy.symm,my⟩⟩ yz,
      start_after hy hz xy xz h,ways_sum ⟨x,Finset.mem_erase.mpr ⟨xy,mx⟩⟩]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (show (starts s).erase y ⊆ starts (s.erase y) from
        fun _ ha => starts_erase (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1)
      (fun _ _ _ => Nat.zero_le _))
    rw [← Finset.add_sum_erase _ _ vy,← Finset.add_sum_erase _ (fun a => ways ((s.erase y).erase a)) vx,
      Finset.erase_right_comm (s := starts s) (a := x) (b := y),
      Finset.erase_right_comm (s := s) (a := x) (b := y)]
    apply Nat.add_le_add
    · simp [Finset.erase_right_comm (s := s) (a := y) (b := x)]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨ax,ha'⟩ := Finset.mem_erase.mp ha
    obtain ⟨ay,ma⟩ := Finset.mem_erase.mp ha'
    by_cases az : a = z
    · simp [yz.symm,az]
    rw [ite_eq_right ay,ite_eq_right az,Finset.erase_right_comm (s := s) (a := x),
      Finset.erase_right_comm (s := s) (a := y)]
    exact ih _ (Finset.erase_ssubset (starts_sub s ma)) (starts_erase hx ax.symm)
      (starts_erase hy ay.symm) (starts_erase hz (Ne.symm az)) (guarded_tail h a)

theorem path_constraint (hx : x ∈ starts s) (hy : y ∈ starts s) (hz : z ∈ starts s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (h : guarded s x y z) :
    ways s ≤ 2 * votes s y x + votes s z y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := ⟨x,starts_sub _ hx⟩
    have hy' : y ∈ (starts s).erase x := Finset.mem_erase.mpr ⟨xy.symm,hy⟩
    have aux (g : α → ℕ) : ∑ a ∈ starts s, g a = g x + (g y +
        ∑ a ∈ ((starts s).erase x).erase y, g a) := by
      rw [← Finset.add_sum_erase _ g hx,← Finset.add_sum_erase _ g hy']
    rw [ways_sum hs,votes_sum hs xy.symm,votes_sum hs yz.symm,aux,aux,aux]
    simp only [xy,xz,yz,↓reduceIte]
    have ha := second_mass hx hy hz xy xz yz h
    have he : votes (s.erase x) y z + votes (s.erase x) z y = ways (s.erase x) :=
      vote_total (Finset.mem_erase.mpr ⟨xy.symm,starts_sub _ hy⟩) yz
    rw [mul_add,mul_add,Finset.mul_sum]
    have hn : ∀ a ∈ ((starts s).erase x).erase y,
        ways (s.erase a) ≤ 2 * (if a = y then ways (s.erase a) else
        if a = x then 0 else votes (s.erase a) y x) +
        (if a = z then ways (s.erase a) else if a = y then 0 else votes (s.erase a) z y) := by
      intro a hm
      obtain ⟨ay,hv⟩ := Finset.mem_erase.mp hm
      obtain ⟨ax,ma⟩ := Finset.mem_erase.mp hv
      by_cases az : a = z
      · rw [ite_eq_left az]; omega
      simp only [ay,ax,az,↓reduceIte]
      exact ih _ (Finset.erase_ssubset (starts_sub _ ma)) (starts_erase hx ax.symm)
        (starts_erase hy ay.symm) (starts_erase hz (Ne.symm az)) (guarded_tail h a)
    have hu := Finset.sum_le_sum hn
    rw [Finset.sum_add_distrib] at hu
    omega

theorem guard_swap {β : Type*} [PartialOrder β] {t : Finset β} {a b c : β}
    (h : guarded t a b c) : guarded t a c b := fun v hv e => (h v hv e).symm

/-- Three minimal letters, none of which can by itself release a successor
even after deleting any other minimal letters outside the triple. -/
theorem guarded_three (hx : x ∈ starts s) (hy : y ∈ starts s) (hz : z ∈ starts s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : guarded s x y z) (b : guarded s y x z) (c : guarded s z x y) :
    reaches s 3 := by
  by_contra hn
  have no (i j : α) (hi : i ∈ starts s) (hj : j ∈ starts s) (ne : i ≠ j) :
      3 * votes s i j < ways s ∨ 3 * votes s j i < ways s := by
    by_contra! h
    exact hn ⟨i,starts_sub _ hi,j,starts_sub _ hj,ne,by
      change ways s ≤ 3 * min (votes s i j) (votes s j i)
      omega⟩
  have h₁ := path_constraint hx hy hz xy xz yz a
  have h₂ := path_constraint hx hz hy xz xy yz.symm (guard_swap a)
  have h₃ := path_constraint hy hx hz xy.symm yz xz b
  have h₄ := path_constraint hy hz hx yz xy.symm xz.symm (guard_swap b)
  have h₅ := path_constraint hz hx hy xz.symm yz.symm xy c
  have h₆ := path_constraint hz hy hx yz.symm xz.symm xy.symm (guard_swap c)
  have := no x y hx hy xy
  have := no x z hx hz xz
  have := no y z hy hz yz
  omega

end
end PosetBalanceOneThird
