import PosetBalanceOneThird.PboExtremal
import Mathlib.Data.Nat.Fib.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section

/-- An induced suborder of a powerset. The absent index is i. -/
def tile (i : ℕ) : Finset ℕ := insert (i+1) (Finset.range i)

theorem tile_eq (i j : ℕ) : tile i = tile j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg Finset.card h
    simp [tile] at e
    exact e
  exact congrArg tile

theorem tile_lt (i j : ℕ) : tile i < tile j ↔ i + 2 ≤ j := by
  rw [Finset.ssubset_def]
  constructor
  · rintro ⟨h,g⟩
    have hm := h (show i+1 ∈ tile i by simp [tile])
    have hn : i ≠ j := fun e => g (e ▸ Finset.Subset.refl _)
    simp [tile] at hm
    omega
  intro h
  constructor
  · intro a ha
    simp [tile] at ha ⊢
    omega
  intro e
  have hn := e (show j+1 ∈ tile j by simp [tile])
  simp [tile] at hn
  omega

def fence (p : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | n+1 => insert (tile p) (fence (p+1) n)

theorem mem_fence (p n : ℕ) (x : Finset ℕ) :
    x ∈ fence p n ↔ ∃ i, p ≤ i ∧ i < p+n ∧ x = tile i := by
  induction n generalizing p with
  | zero => simp [fence]; intro i h h'; omega
  | succ n ih =>
    rw [fence,Finset.mem_insert,ih]
    constructor
    · rintro (e|⟨i,hi,hj,e⟩)
      · exact ⟨p,le_rfl,by omega,e⟩
      exact ⟨i,hi.trans' (by omega),by omega,e⟩
    rintro ⟨i,hi,hj,rfl⟩
    by_cases h : i = p
    · exact Or.inl (h ▸ rfl)
    exact Or.inr ⟨i,by omega,by omega,rfl⟩

theorem fence_out (p n i : ℕ) (h : i < p) : tile i ∉ fence p n := by
  simp only [mem_fence,tile_eq]
  rintro ⟨j,hj,_,rfl⟩
  omega

theorem first_only (a : Finset ℕ) (t : Finset (Finset ℕ)) (h : ∀ b ∈ t, a < b) :
    orders (insert a t) = (orders t).image (List.cons a) := by
  have e : insert a t = {a} ∪ t := by simp
  rw [e, orders_sum (by simpa using h : ∀ b ∈ ({a} : Finset (Finset ℕ)), ∀ c ∈ t, b < c),
    orders_single]
  ext l
  simp [catWord]

theorem fence_orders (p n : ℕ) : orders (fence p (n+2)) =
    (orders (fence (p+1) (n+1))).image (List.cons (tile p)) ∪
    (orders (fence (p+2) n)).image (fun l => tile (p+1) :: tile p :: l) := by
  let a := tile p
  let b := tile (p+1)
  let r := fence (p+2) n
  have ha : a ∉ r := fence_out _ _ _ (by omega)
  have hb : b ∉ r := fence_out _ _ _ (by omega)
  have hab : a ≠ b := by simp [a,b,tile_eq]
  have hn : a ∉ insert b r := by simp [hab,ha]
  have hu : ∀ c ∈ r, a < c := by
    intro c hc
    obtain ⟨i,hi,_,rfl⟩ := (mem_fence _ _ _).mp hc
    exact (tile_lt _ _).mpr hi
  have hv : ∀ c ∈ r, ¬ c < b := by
    intro c hc
    obtain ⟨i,hi,_,rfl⟩ := (mem_fence _ _ _).mp hc
    simp only [b,tile_lt]
    omega
  have h₁ : ¬ a < b := by simp [a,b,tile_lt]
  have h₂ : ¬ b < a := by simp [a,b,tile_lt]; omega
  have e : (insert a (insert b r)).erase b = insert a r := by
    rw [Finset.erase_insert_of_ne hab,Finset.erase_insert hb]
  change orders (insert a (insert b r)) = (orders (insert b r)).image (List.cons a) ∪
    (orders r).image (fun l => b :: a :: l)
  ext l
  cases l with
  | nil =>
    have he : [] ∉ orders (insert a (insert b r)) := by
      intro hh
      have hm := (mem_orders.mp hh).1 a
      simp at hm
    simp [he]
  | cons d l =>
    rw [mem_orders,ext_cons]
    by_cases hd : d = a
    · subst d
      rw [Finset.erase_insert hn,← mem_orders]
      have ht (c) (hc : c ∈ r) := (hu c hc).asymm
      simp [h₂,hab.symm]; exact fun _ => ht
    by_cases hg : d = b
    · subst d
      rw [e,← mem_orders,first_only _ _ hu]
      simp [h₁,hab,hab.symm]; exact fun _ _ _ => hv
    have hf : d ∈ r → ¬ ∀ c ∈ insert a (insert b r), ¬ c < d :=
      fun hr h => h a (by simp) (hu d hr)
    simp only [Finset.mem_union,Finset.mem_image,List.cons.injEq,Finset.mem_insert]
    grind

theorem fence_disjoint (p n : ℕ) :
    Disjoint ((orders (fence (p+1) (n+1))).image (List.cons (tile p)))
      ((orders (fence (p+2) n)).image (fun l => tile (p+1) :: tile p :: l)) := by
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
  simp [tile_eq] at hr

theorem fence_card (p n : ℕ) : (orders (fence p n)).card = Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction generalizing p with
  | zero => simp [fence,orders_empty]
  | one => simp [fence,orders_single]
  | more n ih ij =>
    rw [fence_orders,Finset.card_union_of_disjoint (fence_disjoint p n),
      Finset.card_image_of_injective _ (by intro x y h; simpa using h),
      Finset.card_image_of_injective _ (by intro x y h; simpa using h),ij,ih,
      Nat.fib_add_two (n := n+1),add_comm]

theorem fence_vote_step (p n : ℕ) (x y : Finset ℕ) :
    votes (fence p (n+2)) x y =
      ((orders (fence (p+1) (n+1))).filter (fun l =>
        (tile p :: l).idxOf x < (tile p :: l).idxOf y)).card +
      ((orders (fence (p+2) n)).filter (fun l =>
        (tile (p+1) :: tile p :: l).idxOf x < (tile (p+1) :: tile p :: l).idxOf y)).card := by
  rw [votes,fence_orders,Finset.filter_union,Finset.card_union_of_disjoint
    ((fence_disjoint p n).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_image, Finset.filter_image,Finset.card_image_of_injective _
      (by intro a b h; simpa using h),Finset.card_image_of_injective _
      (by intro a b h; simpa using h)]

theorem fence_inverse (p m n : ℕ) :
    votes (fence p (m+n+2)) (tile (p+m+1)) (tile (p+m)) = Nat.fib (m+1) * Nat.fib (n+1) := by
  induction m using Nat.twoStepInduction generalizing p with
  | zero => simp [fence_vote_step,tile_eq,fence_card]
  | one =>
    rw [show 1+n+2 = (n+1)+2 by omega,fence_vote_step]
    have e : votes (fence (p+1) (n+2)) (tile (p+1+1)) (tile (p+1)) = Nat.fib (n+1) := by
      simp [fence_vote_step,tile_eq,fence_card]
    unfold votes at e
    simp [tile_eq]
    simpa [List.idxOf_cons,tile_eq,show p ≠ p + 1 + 1 by omega,Nat.succ_le_iff] using e
  | more m ih ij =>
    rw [show m+2+n+2 = (m+n+2)+2 by omega,fence_vote_step]
    have e := ij (p+1)
    have d := ih (p+2)
    rw [show p+1+(m+1) = p+(m+2) by omega,show m+1+n+2 = m+n+2+1 by omega] at e
    rw [show p+2+m = p+(m+2) by omega] at d
    unfold votes at d e
    have ha : p ≠ p + (m+2) := by omega
    have hb : p ≠ p + (m+2) + 1 := by omega
    have hc : p+1 ≠ p + (m+2) := by omega
    have hd : p+1 ≠ p + (m+2) + 1 := by omega
    simp only [List.idxOf_cons,beq_iff_eq,tile_eq,ha,hb,hc,hd,↓reduceIte,
      Nat.add_lt_add_iff_right,d,e]
    rw [Nat.fib_add_two (n := m+1),add_mul,add_comm]

end
end PosetBalanceOneThird
