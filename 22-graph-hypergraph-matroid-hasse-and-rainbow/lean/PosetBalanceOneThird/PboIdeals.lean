import PosetBalanceOneThird.PboFilters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

abbrev backwardsOrder (β : Type*) [PartialOrder β] : PartialOrder β :=
  (inferInstance : PartialOrder βᵒᵈ)

theorem dual_ways (s : Finset α) :
    @ways α (backwardsOrder α) _ s = ways s := by
  have hd (l : List α) : @extension α (backwardsOrder α) s l.reverse ↔ extension s l := by
    have e : (fun a b : α => @forward α (backwardsOrder α) b a) = forward := by
      funext a b
      exact propext (and_congr (ne_comm) Iff.rfl)
    simp only [extension,List.mem_reverse,List.pairwise_reverse,e]
  have he : @orders α (backwardsOrder α) _ s = (orders s).image List.reverse := by
    ext l
    rw [@mem_orders α (backwardsOrder α) _ s l,Finset.mem_image]
    constructor
    · intro h
      exact ⟨l.reverse,mem_orders.mpr ((hd _).mp (by simpa using h)),List.reverse_reverse l⟩
    rintro ⟨m,hm,rfl⟩
    exact (hd m).mpr (mem_orders.mp hm)
  unfold ways
  rw [he,Finset.card_image_of_injective _ List.reverse_injective]

def lowerClosed (s : Finset α) := ∀ a ∈ s, ∀ b : α, b < a → b ∈ s

theorem ideals_product {a b : Finset α} (ha : lowerClosed a) (hb : lowerClosed b) :
    ways a * ways b ≤ ways (a ∩ b) * ways (a ∪ b) := by
  rw [← dual_ways a, ← dual_ways b, ← dual_ways (a ∩ b), ← dual_ways (a ∪ b)]
  exact @filters_product α (backwardsOrder α) _ a b ha hb

def initial (x : α) (l : List α) := (l.take (l.idxOf x)).toFinset

def compatible (x : α) (s : Finset α) : Prop :=
  x ∉ s ∧ lowerClosed s ∧ ∀ b : α, b < x → b ∈ s

variable [Fintype α] {x : α} {s : Finset α}

def rest (x : α) (s : Finset α) : Finset α := (insert x s)ᶜ

theorem ext_decompose {l : List α} (hl : extension Finset.univ l) (x : α) :
    ∃ u v, l = u ++ x :: v ∧ x ∉ u ∧ initial x l = u.toFinset ∧
      compatible x u.toFinset ∧ extension u.toFinset u ∧ extension (rest x u.toFinset) v := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ((hl.1 x).mpr (Finset.mem_univ x))
  obtain ⟨hu,hr,hb⟩ := List.pairwise_append.mp hl.2
  obtain ⟨hx,hv⟩ := List.pairwise_cons.mp hr
  have hn : x ∉ u := fun h => (hb _ h x (by simp)).1 rfl
  have hm (a : α) : a ∈ u ∨ a = x ∨ a ∈ v := by
    simpa using (hl.1 a).mpr (Finset.mem_univ a)
  refine ⟨u,v,rfl,hn,?_,⟨by simpa using hn,?_,?_⟩,⟨by simp,hu⟩,⟨?_,hv⟩⟩
  · simp [initial,List.idxOf_append_of_notMem hn]
  · intro a ha b h
    rw [List.mem_toFinset] at ha ⊢
    by_contra e
    exact (hb a ha b (List.mem_cons.mpr ((hm b).resolve_left e))).2 h
  · intro b h
    rw [List.mem_toFinset]
    by_contra e
    exact (hx b (((hm b).resolve_left e).resolve_left h.ne)).2 h
  intro a
  simp only [rest,Finset.mem_compl,Finset.mem_insert,List.mem_toFinset]
  constructor
  · intro h
    exact not_or.mpr ⟨(hx a h).1.symm,fun e => (hb a e a (by simp [h])).1 rfl⟩
  intro h
  exact ((hm a).resolve_left (not_or.mp h).2).resolve_left (not_or.mp h).1

theorem compose_full (h : compatible x s) {u v : List α}
    (hu : extension s u) (hv : extension (rest x s) v) :
    extension Finset.univ (u ++ x::v) ∧ initial x (u ++ x :: v) = s := by
  have hn : x ∉ u := fun e => h.1 ((hu.1 x).mp e)
  have ht : u.toFinset = s := Finset.ext (by simp [hu.1])
  refine ⟨⟨?_,List.pairwise_append.mpr ⟨hu.2,List.pairwise_cons.mpr ⟨?_,hv.2⟩,?_⟩⟩,
    by simp [initial,List.idxOf_append_of_notMem hn,ht]⟩
  · intro a
    simp only [List.mem_append,List.mem_cons,Finset.mem_univ,hu.1,hv.1,rest,
      Finset.mem_compl,Finset.mem_insert]
    tauto
  · intro a ha
    have e := (hv.1 a).mp ha
    simp only [rest,Finset.mem_compl,Finset.mem_insert,not_or] at e
    exact ⟨Ne.symm e.1,fun g => e.2 (h.2.2 a g)⟩
  intro a ha b hb
  have ea := (hu.1 a).mp ha
  have eb : b ∉ s := by
    rcases List.mem_cons.mp hb with rfl|hm
    · exact h.1
    exact fun h' => Finset.mem_compl.mp ((hv.1 _).mp hm) (Finset.mem_insert_of_mem h')
  exact ⟨fun e => eb (e ▸ ea),fun g => eb (h.2.1 a ea b g)⟩

def mass (x : α) (s : Finset α) : ℕ :=
  ((orders Finset.univ).filter fun l => initial x l = s).card

theorem mass_zero (h : ¬ compatible x s) : mass x s = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨he,hm⟩ := Finset.mem_filter.mp hl
  obtain ⟨u,_,_,_,eq,hc,_⟩ := ext_decompose (mem_orders.mp he) x
  exact h ((eq.symm.trans hm) ▸ hc)

theorem mass_value (h : compatible x s) : mass x s = ways s * ways (rest x s) := by
  let f := fun p : List α × List α => p.1 ++ x :: p.2
  have e : ((orders Finset.univ).filter fun l => initial x l = s) =
      (orders s ×ˢ orders (rest x s)).image f := by
    ext l
    rw [Finset.mem_filter,Finset.mem_image,mem_orders]
    constructor
    · rintro ⟨he,hm⟩
      obtain ⟨u,v,rfl,_,eq,_,hu,hv⟩ := ext_decompose he x
      rw [← hm,eq]
      exact ⟨(u,v),Finset.mem_product.mpr ⟨mem_orders.mpr hu,mem_orders.mpr hv⟩,rfl⟩
    rintro ⟨p,hp,rfl⟩
    exact compose_full h (mem_orders.mp (Finset.mem_product.mp hp).1)
      (mem_orders.mp (Finset.mem_product.mp hp).2)
  have hi : Set.InjOn f (↑(orders s ×ˢ orders (rest x s) : Finset (List α × List α))) := by
    intro p hp q hq he
    have hl := (extension_length (mem_orders.mp (Finset.mem_product.mp hp).1)).trans
      (extension_length (mem_orders.mp (Finset.mem_product.mp hq).1)).symm
    exact Prod.ext (List.append_inj_left he hl) (List.cons.inj (List.append_inj_right he hl)).2
  rw [mass,e,Finset.card_image_of_injOn hi,Finset.card_product]
  rfl

theorem rest_up (h : compatible x s) : upwards (rest x s) := by
  intro a ha b g
  simp only [rest,Finset.mem_compl,Finset.mem_insert,not_or] at ha ⊢
  exact ⟨fun e => ha.2 (h.2.2 a (e ▸ g)),fun hb => ha.2 (h.2.1 b hb a g)⟩

theorem mass_product (x : α) (a b : Finset α) :
    mass x a * mass x b ≤ mass x (a ∩ b) * mass x (a ∪ b) := by
  by_cases ha : compatible x a
  case neg => simp [mass_zero ha]
  by_cases hb : compatible x b
  case neg => simp [mass_zero hb]
  have hi : compatible x (a ∩ b) := by
    simp only [compatible,lowerClosed,Finset.mem_inter] at *
    grind
  have hu : compatible x (a ∪ b) := by
    simp only [compatible,lowerClosed,Finset.mem_union] at *
    grind
  have he : rest x (a ∪ b) = rest x a ∩ rest x b := by
    ext v; simp [rest]; tauto
  have hd : rest x (a ∩ b) = rest x a ∪ rest x b := by
    ext v; simp [rest]; tauto
  rw [mass_value ha,mass_value hb,mass_value hi,mass_value hu,he,hd,
    mul_mul_mul_comm, mul_mul_mul_comm (ways (a ∩ b)),
    mul_comm (ways (rest x a ∪ rest x b))]
  exact Nat.mul_le_mul (ideals_product ha.2.1 hb.2.1)
    (filters_product (rest_up ha) (rest_up hb))

end
end PosetBalanceOneThird
