import PosetBalanceOneThird.PboWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- The event counted is a full extension with exactly k letters before z.
The order is read left to right. -/
def rankEvent (z : α) (k : ℕ) : Set (List α) :=
  {l | extension Finset.univ l ∧ ∃ a b : List α, l = a ++ z :: b ∧ a.length = k}

def rankCount (z : α) (k : ℕ) : ℕ := (rankEvent z k).ncard

theorem rank_bound (z : α) (k : ℕ) (h : Fintype.card α ≤ k) :
    rankCount z k = 0 := by
  classical
  have he : rankEvent z k = ∅ := by
    ext l
    change (_ ∧ _) ↔ False
    rw [iff_false]
    rintro ⟨hl,a,b,rfl,rfl⟩
    have hh := extension_length hl
    simp only [List.length_append,List.length_cons,Finset.card_univ] at hh
    omega
  simp [rankCount,he]

variable [DecidableEq α] [DecidableLT α]

theorem rank_path (z : α) (ds : List Bool)
    (h : ds.length + 1 = Fintype.card α) :
    (rankCount z (ds.count false) : ℝ) = countPath z (Finset.univ.erase z) ds := by
  let s := Finset.univ.erase z
  have hz : z ∉ s := Finset.notMem_erase _ _
  have hs : ds.length = s.card := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have ht : insert z s = Finset.univ := Finset.insert_erase (Finset.mem_univ z)
  have he (p : Frame α) : p ∈ frames z ds s ↔ extension Finset.univ (joinAt z p) ∧
      p.1.length = ds.count false ∧ p.2.length = ds.count true := by
    rw [frame_spec ds hz hs,ht]
  have hc : ds.count false + ds.count true = ds.length := by
    clear h hs he
    induction ds with
    | nil => rfl
    | cons b ds ih => cases b <;> simp <;> omega
  have hr : rankEvent z (ds.count false) =
      ↑((frames z ds s).image (joinAt z)) := by
    ext l
    rw [Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨hl,a,b,rfl,ha⟩
      have hlen := extension_length hl
      simp only [List.length_append,List.length_cons,Finset.card_univ] at hlen
      refine ⟨(a,b.reverse),(he _).mpr ?_, by simp [joinAt]⟩
      simp only [joinAt,List.reverse_reverse,List.length_reverse]
      exact ⟨hl,ha,by omega⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨((he p).mp hp).1,p.1,p.2.reverse,rfl,((he p).mp hp).2.1⟩
  have hin : Set.InjOn (joinAt z) ↑(frames z ds s) := by
    intro p hp q hq e
    have hlen := (((he p).mp hp).2.1).trans (((he q).mp hq).2.1.symm)
    unfold joinAt at e
    have ea := List.append_inj_left e hlen
    have eb := List.append_inj_right e hlen
    exact Prod.ext ea (by simpa using eb)
  rw [rankCount,hr,Set.ncard_coe_finset,Finset.card_image_of_injOn hin,frame_count]

theorem stanley_inside (z : α) (k : ℕ) (h : k + 3 ≤ Fintype.card α) :
    rankCount z k * rankCount z (k+2) ≤ rankCount z (k+1) ^ 2 := by
  let ds := List.replicate k false ++ List.replicate (Fintype.card α - k - 3) true
  have hl : ds.length + 3 = Fintype.card α := by
    simp only [ds,List.length_append,List.length_replicate]; omega
  have hc : ds.count false = k := by simp [ds,List.count_replicate]
  have hp := path_log_concave z (Finset.univ.erase z) ds (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega)
  rw [← rank_path z _ (by simp only [List.length_cons]; omega),
      ← rank_path z _ (by simp only [List.length_cons]; omega),
      ← rank_path z _ (by simp only [List.length_cons]; omega)] at hp
  simp [hc] at hp
  rw [mul_comm]
  exact_mod_cast hp

end

/-- Stanley's inequality for arbitrary finite partial orders. The three one-based
ranks here are k+1, k+2, k+3. Positions past the last are allowed. -/
theorem stanley {α : Type*} [PartialOrder α] [Fintype α] (z : α) (k : ℕ) :
    rankCount z k * rankCount z (k+2) ≤ rankCount z (k+1) ^ 2 := by
  classical
  by_cases h : k + 3 ≤ Fintype.card α
  · exact stanley_inside z k h
  rw [rank_bound z (k+2) (by omega),mul_zero]
  exact Nat.zero_le _

end PosetBalanceOneThird
