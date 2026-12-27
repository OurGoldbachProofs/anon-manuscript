import PosetBalanceOneThird.PboOrdinal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

theorem orders_single (a : α) : orders {a} = {[a]} := by
  ext l
  rw [mem_orders,Finset.mem_singleton]
  cases l with
  | nil => simp [extension]
  | cons b l =>
    rw [ext_cons,Finset.mem_singleton,List.cons.injEq]
    by_cases h : b = a
    · subst b
      simp [← mem_orders,orders_empty]
    simp [h]

theorem pair_orders [DecidableLT α] (a b : α) (ab : a ≠ b) (ba : ¬ b < a) :
    orders {a,b} = if a < b then {[a,b]} else {[a,b],[b,a]} := by
  have h₁ : ({a,b} : Finset α).erase a = {b} := by simp [ab]
  have h₂ : ({a,b} : Finset α).erase b = {a} := by rw [Finset.erase_insert_of_ne ab]; simp
  ext l
  cases l with
  | nil =>
    rw [mem_orders]
    split <;> simp [extension] <;> exact ⟨a,by simp⟩
  | cons c l =>
    rw [mem_orders,ext_cons]
    by_cases h : c = a
    · subst c
      rw [h₁,← mem_orders,orders_single]
      split <;> simp [ba,ab]
    by_cases g : c = b
    · subst c
      rw [h₂,← mem_orders,orders_single]
      split <;> simp_all
    split <;> simp [h,g]

theorem pair_exact (a b : α) (ab : a ≠ b) (ha : ¬ a < b) (hb : ¬ b < a) :
    exactBalance {a,b} 2 := by
  classical
  have he := pair_orders a b ab hb
  rw [ite_eq_right ha] at he
  refine ⟨orders_pos _,⟨a,by simp,b,by simp,ab,?_⟩,?_⟩
  · simp only [minority,votes,he,Finset.filter_insert,Finset.filter_singleton]; simp [ab,ab.symm]
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [minority,votes,he,Finset.filter_insert,Finset.filter_singleton] <;> simp [ab,ab.symm]

def triple (s : Finset α) : Prop :=
  ∃ a b c, s = {a,b,c} ∧ a < b ∧ a ≠ c ∧ b ≠ c ∧
    ¬ a < c ∧ ¬ c < a ∧ ¬ b < c ∧ ¬ c < b

theorem triple_orders (a b c : α) (ab : a < b) (ac : a ≠ c) (bc : b ≠ c)
    (hac : ¬ a < c) (hca : ¬ c < a) (hbc : ¬ b < c) (hcb : ¬ c < b) :
    orders {a,b,c} = {[a,b,c],[a,c,b],[c,a,b]} := by
  classical
  ext l
  cases l with
  | nil =>
    rw [mem_orders]
    have hn : ¬ extension {a,b,c} [] := fun h => by
      have ht := (h.1 a).mpr (by simp)
      simp at ht
    simp [hn]
  | cons d l =>
    rw [mem_orders,ext_cons]
    by_cases hd : d = a
    · subst d
      rw [show ({a,b,c} : Finset α).erase a = {b,c} by simp [ab.ne,ac],
        ← mem_orders,pair_orders b c bc hcb]
      simp [ac,ab.asymm,hca,hbc]
    by_cases hc : d = c
    · subst d
      rw [show ({a,b,c} : Finset α).erase c = {a,b} by rw [Finset.erase_insert_of_ne ac, Finset.erase_insert_of_ne bc]; simp,
        ← mem_orders,pair_orders a b ab.ne ab.asymm]
      simp [ac.symm,hac,hbc,ab]
    by_cases hb : d = b
    · subst d
      simp [hd,hc,ab]
    simp [hd,hb,hc]

set_option maxHeartbeats 900000 in
theorem triple_exact (s : Finset α) (h : triple s) : exactBalance s 3 := by
  obtain ⟨a,b,c,rfl,ab,ac,bc,hac,hca,hbc,hcb⟩ := h
  have he := triple_orders a b c ab ac bc hac hca hbc hcb
  have h₁ := ab.ne
  have h₂ := h₁.symm
  have h₃ := ac.symm
  have h₄ := bc.symm
  refine ⟨orders_pos _,⟨a,by simp,c,by simp,ac,?_⟩,?_⟩
  · simp only [minority,votes,he,Finset.filter_insert,Finset.filter_singleton]; simp [ac,h₃,bc]
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp only [minority,votes,he,Finset.filter_insert,Finset.filter_singleton] <;> simp [h₁,h₂,h₃,h₄,ac,bc]

def series (ss : List (Finset α)) : Finset α := ss.foldr (· ∪ ·) ∅

theorem mem_series {β : Type*} [DecidableEq β] (ss : List (Finset β)) (a : β) :
    a ∈ series ss ↔ ∃ t ∈ ss, a ∈ t := by
  induction ss with
  | nil => simp [series]
  | cons s ss ih =>
    change a ∈ s ∪ series ss ↔ _
    simp [ih]

theorem series_bounds (ss : List (Finset α))
    (h : ss.Pairwise fun s t => ∀ a ∈ s, ∀ b ∈ t, a < b)
    (hb : ∀ s ∈ ss, (∃ a, s = {a}) ∨ triple s) :
    atMost (series ss) 3 ∧ ((∃ s ∈ ss, triple s) → reaches (series ss) 3) := by
  induction ss with
  | nil => simp [series,atMost]
  | cons s ss ih =>
    obtain ⟨hp,ht⟩ := List.pairwise_cons.mp h
    have he (a : α) (ha : a ∈ s) (b : α) (hb' : b ∈ series ss) : a < b := by
      obtain ⟨t,hm,hn⟩ := (mem_series _ _).mp hb'
      exact hp t hm a ha b hn
    obtain ⟨hu,hl⟩ := ih ht fun t hm => hb t (List.mem_cons_of_mem _ hm)
    constructor
    · apply upper_sum he _ hu
      rcases hb s (List.mem_cons_self ..) with ⟨a,rfl⟩|hs
      · simp [atMost,minority,votes_self]
      exact (triple_exact _ hs).2.2
    rintro ⟨t,hm,hn⟩
    apply lower_sum he
    rcases List.mem_cons.mp hm with rfl|ht'
    · exact Or.inl (triple_exact _ hn).2.1
    exact Or.inr (hl ⟨t,ht',hn⟩)

theorem series_exact (ss : List (Finset α))
    (h : ss.Pairwise fun s t => ∀ a ∈ s, ∀ b ∈ t, a < b)
    (hb : ∀ s ∈ ss, (∃ a, s = {a}) ∨ triple s) (ht : ∃ s ∈ ss, triple s) :
    exactBalance (series ss) 3 :=
  ⟨orders_pos _,(series_bounds ss h hb).2 ht,(series_bounds ss h hb).1⟩

end
end PosetBalanceOneThird
