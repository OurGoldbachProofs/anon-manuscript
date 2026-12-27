import PosetBalanceOneThird.PboWords
import Mathlib.Data.List.Permutation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def orders (s : Finset α) : Finset (List α) := by
  classical
  exact s.toList.permutations.toFinset.filter (extension s)

variable {s t : Finset α} {l : List α}

theorem mem_orders : l ∈ orders s ↔ extension s l := by
  classical
  simp only [orders,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [List.perm_ext_iff_of_nodup (extension_nodup h) s.nodup_toList]
  simpa only [Finset.mem_toList] using h.1

theorem orders_empty : orders (∅ : Finset α) = {[]} := by
  ext l
  rw [mem_orders,Finset.mem_singleton]
  constructor
  · intro h
    exact List.eq_nil_of_length_eq_zero (extension_length h)
  rintro rfl
  simp [extension]

theorem ext_cons (a : α) :
    extension s (a::l) ↔ a ∈ s ∧ (∀ b ∈ s, ¬ b < a) ∧ extension (s.erase a) l := by
  have hn : ¬ a < a := lt_irrefl _
  simp only [extension,List.mem_cons,Finset.mem_erase,List.pairwise_cons,forward]
  grind

theorem orders_pos (s : Finset α) : 0 < (orders s).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,orders_empty,Finset.card_singleton]; decide
    obtain ⟨a,ha,hm⟩ := Finset.exists_minimal h
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (ih _ (Finset.erase_ssubset ha))
    exact Finset.card_pos.mpr ⟨a::l,mem_orders.mpr ((ext_cons a).mpr
      ⟨ha,fun _ hx e => e.not_ge (hm hx e.le),mem_orders.mp hl⟩)⟩

def votes (s : Finset α) (x y : α) : ℕ :=
  ((orders s).filter fun l => l.idxOf x < l.idxOf y).card

def minority (s : Finset α) (x y : α) : ℕ := min (votes s x y) (votes s y x)

def reaches (s : Finset α) (d : ℕ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (orders s).card ≤ d * minority s x y

def atMost (s : Finset α) (d : ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, d * minority s x y ≤ (orders s).card

def exactBalance (s : Finset α) (d : ℕ) : Prop :=
  0 < (orders s).card ∧ reaches s d ∧ atMost s d

theorem votes_self (s : Finset α) (x : α) : votes s x x = 0 := by simp [votes]

theorem minority_comm (s : Finset α) (x y : α) : minority s x y = minority s y x :=
  min_comm _ _


theorem separated {β : Type*} [PartialOrder β] {u v : Finset β}
    (h : ∀ a ∈ u, ∀ b ∈ v, a < b) {a : β} (ha : a ∈ u) : a ∉ v :=
  fun ht => (h a ha a ht).false

theorem split_order (h : ∀ a ∈ s, ∀ b ∈ t, a < b)
    (hl : extension (s ∪ t) l) :
    ∃ u v, extension s u ∧ extension t v ∧ l = u ++ v := by
  induction l generalizing s with
  | nil =>
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
      List.not_mem_nil ((hl.1 a).mpr (Finset.mem_union_left _ ha))
    subst s
    exact ⟨[],[],by simp [extension],by simpa using hl,rfl⟩
  | cons a l ih =>
    obtain ⟨ha,hb,hc⟩ := (ext_cons _).mp hl
    rcases Finset.mem_union.mp ha with hs|ht
    · have he : (s ∪ t).erase a = s.erase a ∪ t := by
        have hx := separated h hs
        ext b
        simp only [Finset.mem_erase,Finset.mem_union]; grind
      rw [he] at hc
      obtain ⟨u,v,hu,hv,hj⟩ := ih (fun x hx => h x (Finset.mem_of_mem_erase hx)) hc
      exact ⟨a::u,v,(ext_cons a).mpr ⟨hs,fun x hx => hb x (Finset.mem_union_left _ hx),
        hu⟩,hv,by rw [hj]; rfl⟩
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      hb x (Finset.mem_union_left _ hx) (h x hx a ht)
    subst s
    exact ⟨[],a::l,by simp [extension],by simpa using hl,rfl⟩

def catWord {β : Type*} (p : List β × List β) := p.1 ++ p.2

theorem cat_inj (s t : Finset α) :
    Set.InjOn (catWord (β := α)) (↑(orders s ×ˢ orders t : Finset (List α × List α))) := by
  intro p hp q hq he
  have hv := (extension_length (mem_orders.mp (Finset.mem_product.mp hp).1)).trans
    (extension_length (mem_orders.mp (Finset.mem_product.mp hq).1)).symm
  exact Prod.ext (List.append_inj_left he hv) (List.append_inj_right he hv)

theorem orders_sum (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    orders (s ∪ t) = (orders s ×ˢ orders t).image catWord := by
  ext l
  rw [mem_orders,Finset.mem_image]
  constructor
  · intro hl
    obtain ⟨u,v,hu,hv,rfl⟩ := split_order h hl
    exact ⟨(u,v),Finset.mem_product.mpr ⟨mem_orders.mpr hu,mem_orders.mpr hv⟩,rfl⟩
  rintro ⟨⟨u,v⟩,hp,rfl⟩
  have hu : extension s u := mem_orders.mp (Finset.mem_product.mp hp).1
  have hv : extension t v := mem_orders.mp (Finset.mem_product.mp hp).2
  refine ⟨fun a => by simp [catWord,hu.1,hv.1],List.pairwise_append.mpr ⟨hu.2,hv.2,?_⟩⟩
  intro a ha b hb
  have e := h a ((hu.1 a).mp ha) b ((hv.1 b).mp hb)
  exact ⟨e.ne,e.asymm⟩

theorem total_sum (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    (orders (s ∪ t)).card = (orders s).card * (orders t).card := by
  rw [orders_sum h,Finset.card_image_of_injOn (cat_inj s t),Finset.card_product]

theorem votes_left (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    votes (s ∪ t) x y = votes s x y * (orders t).card := by
  unfold votes
  rw [orders_sum h,Finset.filter_image,Finset.card_image_of_injOn
    ((cat_inj s t).mono (Finset.filter_subset _ _)),← Finset.card_product,
    ← Finset.filter_product_left]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  have e := (mem_orders.mp (Finset.mem_product.mp hp).1).1
  simp only [catWord,List.idxOf_append_of_mem ((e x).mpr hx),
    List.idxOf_append_of_mem ((e y).mpr hy)]

theorem votes_right (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {x y : α} (hx : x ∈ t) (hy : y ∈ t) :
    votes (s ∪ t) x y = (orders s).card * votes t x y := by
  unfold votes
  rw [orders_sum h,Finset.filter_image,Finset.card_image_of_injOn
    ((cat_inj s t).mono (Finset.filter_subset _ _)),← Finset.card_product,
    ← Finset.filter_product_right]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  have e := (mem_orders.mp (Finset.mem_product.mp hp).1).1
  have hn (a : α) (ha : a ∈ t) : a ∉ p.1 := fun he => separated h ((e a).mp he) ha
  simp only [catWord,List.idxOf_append_of_notMem (hn _ hx),
    List.idxOf_append_of_notMem (hn _ hy),Nat.add_lt_add_iff_left]

theorem cross_zero (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {x y : α} (hx : x ∈ s) (hy : y ∈ t) :
    minority (s ∪ t) x y = 0 := by
  have e : votes (s ∪ t) y x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp hl
    obtain ⟨u,v,hu,_,rfl⟩ := split_order h (mem_orders.mp he)
    have hr := (hu.1 x).mpr hx
    have hn : y ∉ u := fun h' => separated h ((hu.1 y).mp h') hy
    rw [List.idxOf_append_of_mem hr,List.idxOf_append_of_notMem hn] at hi
    have := List.idxOf_lt_length_of_mem hr
    omega
  simp [minority,e]

theorem left_minor (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    minority (s ∪ t) x y = minority s x y * (orders t).card := by
  rw [minority,minority,votes_left h hx hy,votes_left h hy hx,Nat.mul_min_mul_right]

theorem right_minor (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {x y : α} (hx : x ∈ t) (hy : y ∈ t) :
    minority (s ∪ t) x y = (orders s).card * minority t x y := by
  rw [minority,minority,votes_right h hx hy,votes_right h hy hx,Nat.mul_min_mul_left]

theorem lower_sum (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {d : ℕ} (hd : reaches s d ∨ reaches t d) :
    reaches (s ∪ t) d := by
  rcases hd with ⟨x,hx,y,hy,ne,he⟩|⟨x,hx,y,hy,ne,he⟩
  · refine ⟨x,Finset.mem_union_left _ hx,y,Finset.mem_union_left _ hy,ne,?_⟩
    rw [total_sum h,left_minor h hx hy,← mul_assoc]
    exact Nat.mul_le_mul_right _ he
  refine ⟨x,Finset.mem_union_right _ hx,y,Finset.mem_union_right _ hy,ne,?_⟩
  rw [total_sum h,right_minor h hx hy,mul_left_comm]
  exact Nat.mul_le_mul_left _ he

theorem upper_sum (h : ∀ a ∈ s, ∀ b ∈ t, a < b) {d : ℕ} (hs : atMost s d) (ht : atMost t d) :
    atMost (s ∪ t) d := by
  intro x hx y hy
  rw [total_sum h]
  rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
  · rw [left_minor h a b,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hs _ a _ b)
  · simp [cross_zero h a b]
  · rw [minority_comm]; simp [cross_zero h b a]
  rw [right_minor h a b,mul_left_comm]
  exact Nat.mul_le_mul_left _ (ht _ a _ b)

end
end PosetBalanceOneThird
