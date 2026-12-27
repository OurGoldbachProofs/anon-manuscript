import PosetBalanceOneThird.PboWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def starts (s : Finset α) : Finset α := by
  classical
  exact s.filter fun a => ∀ b ∈ s, ¬ b < a

variable {s : Finset α} {x y : α}

theorem starts_mem {β : Type*} [PartialOrder β] {x : β} {s : Finset β} : x ∈ starts s ↔ x ∈ s ∧ ∀ y ∈ s, ¬ y < x := by
  classical
  rw [starts,Finset.mem_filter]

theorem starts_sub {β : Type*} [PartialOrder β] (s : Finset β) : starts s ⊆ s := fun _ h => (starts_mem.mp h).1

theorem starts_erase (hx : x ∈ starts s) (he : x ≠ y) : x ∈ starts (s.erase y) := by
  obtain ⟨ha,hb⟩ := starts_mem.mp hx
  exact starts_mem.mpr ⟨Finset.mem_erase.mpr ⟨he,ha⟩,
    fun _ hm => hb _ (Finset.mem_of_mem_erase hm)⟩

theorem orders_partition (hs : s.Nonempty) : orders s =
    (starts s).biUnion (fun a => (orders (s.erase a)).image (List.cons a)) := by
  ext l
  rw [mem_orders,Finset.mem_biUnion]
  cases l with
  | nil =>
    have h : ¬ extension s [] := fun e =>
      List.not_mem_nil ((e.1 _).mpr hs.choose_spec)
    simp [h]
  | cons a l =>
    rw [ext_cons]
    simp [starts_mem,mem_orders,and_assoc]

theorem orders_stat (hs : s.Nonempty) (w : List α → ℕ) :
    ∑ l ∈ orders s, w l =
      ∑ a ∈ starts s, ∑ l ∈ orders (s.erase a), w (a :: l) := by
  rw [orders_partition hs,Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_image (fun _ _ _ _ e => (List.cons.inj e).2)
  intro a _ b _ hn
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hr
  exact hn (List.cons.inj hv.symm).1

def ways (s : Finset α) := (orders s).card

theorem ways_sum (hs : s.Nonempty) :
    ways s = ∑ a ∈ starts s, ways (s.erase a) := by
  simpa [ways] using orders_stat hs (fun _ => 1)

theorem first_le (hx : x ∈ starts s) : ways (s.erase x) ≤ ways s := by
  rw [ways_sum ⟨x,starts_sub s hx⟩]
  exact Finset.single_le_sum (f := fun a => ways (s.erase a)) (fun _ _ => Nat.zero_le _) hx

theorem votes_sum (hs : s.Nonempty) (hne : x ≠ y) :
    votes s x y = ∑ a ∈ starts s, if a = x then ways (s.erase a)
      else if a = y then 0 else votes (s.erase a) x y := by
  have e := orders_stat hs (fun l => if l.idxOf x < l.idxOf y then 1 else 0)
  rw [Finset.sum_boole, Nat.cast_id] at e
  rw [votes, e]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : a = x
  · subst a; simp [List.idxOf_cons_ne _ hne,ways]
  by_cases hf : a = y
  · subst a; simp [he]
  simp only [he,hf,↓reduceIte,List.idxOf_cons_ne _ he,List.idxOf_cons_ne _ hf,
    Nat.succ_lt_succ_iff,Finset.sum_boole,Nat.cast_id,votes]

theorem first_vote (hx : x ∈ starts s) (hne : x ≠ y) :
    ways (s.erase x) ≤ votes s x y := by
  rw [votes_sum ⟨x,starts_sub s hx⟩ hne]
  exact le_trans (by simp : ways (s.erase x) ≤
      if x = x then ways (s.erase x) else if x = y then 0 else votes (s.erase x) x y)
    (Finset.single_le_sum (f := fun a => if a = x then ways (s.erase a)
      else if a = y then 0 else votes (s.erase a) x y) (fun _ _ => Nat.zero_le _) hx)

theorem two_vote (h : starts s = {x,y}) (hne : x ≠ y) : votes s x y = ways (s.erase x) := by
  have hm : x ∈ starts s := by simp [h]
  rw [votes_sum ⟨x,starts_sub s hm⟩ hne,h,Finset.sum_pair hne]
  simp [hne.symm]

theorem balanced_by_vote (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (hl : ways s ≤ 3 * votes s x y) (hu : 3 * votes s x y ≤ 2 * ways s) : reaches s 3 := by
  have ht : votes s x y + votes s y x = ways s := vote_total hx hne
  refine ⟨x,hx,y,hy,hne,?_⟩
  change ways s ≤ 3 * min (votes s x y) (votes s y x)
  omega

end
end PosetBalanceOneThird
