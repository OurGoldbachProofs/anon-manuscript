import CondensedAnalytic.LiquidTheory.StripSelection

/-! Construct a partition of every finite grid, spending only
the difference of potentials at each deletion. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b x y z t P Q L : ℝ}
variable {I J : Type} {s t : Finset I} {l : Finset J} {u : I → ℝ} {v : J → ℝ}

def swap (P : I → J → Bool) : J → I → Bool := fun j i => !(P i j)

lemma swap_swap (P : I → J → Bool) : swap (swap P) = P := by
  ext i j; simp [swap]

def part (v : J → ℝ) (l : Finset J) (g : J → Bool) :=
  ∑ j ∈ l, if g j then v j else 0

def horizontal (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) (P : I → J → Bool) :=
  ∑ i ∈ s, root (u i) * root (part v l (P i))

def price (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) (P : I → J → Bool) :=
  horizontal u v s l P + horizontal v u l s (swap P)

lemma swap_price (P : I → J → Bool) :
    price v u l s (swap P) = price u v s l P := by
  rw [price,swap_swap,price,add_comm]

def Works (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) :=
  ∃ P, price u v s l P ≤ K * credit u s * credit v l

lemma works_swap : Works u v s l ↔ Works v u l s := by
  constructor
  · rintro ⟨P,h⟩
    exact ⟨swap P,by rw [swap_price,mul_right_comm]; exact h⟩
  rintro ⟨P,h⟩
  exact ⟨swap P,by rw [swap_price,mul_right_comm]; exact h⟩

lemma empty_works (u : I → ℝ) (v : J → ℝ) (l : Finset J) : Works u v ∅ l :=
  ⟨fun _ _ => true,by simp [price,horizontal,part,credit,total]⟩

def includeRows (t : Finset I) (P : I → J → Bool) :=
  fun i j => if i ∈ t then true else P i j

lemma include_price (ht : t ⊆ s) (P : I → J → Bool) :
    price u v s l (includeRows t P) =
      pay u t * root (mass v l) + price u v (s \ t) l P := by
  have hh : horizontal u v s l (includeRows t P) =
      pay u t * root (mass v l) + horizontal u v (s \ t) l P := by
    unfold horizontal
    rw [← sum_sdiff ht,pay,sum_mul,add_comm]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [includeRows,hi,part,mass]
    exact sum_congr rfl fun i hi => by simp only [part,includeRows,ite_eq_right (mem_sdiff.mp hi).2]
  have hv : horizontal v u l s (swap (includeRows t P)) = horizontal v u l (s \ t) (swap P) := by
    refine sum_congr rfl fun j _ => congrArg (fun x => root (v j) * root x) ?_
    rw [part,part,← sum_sdiff ht]
    have hz : ∑ i ∈ t, (if swap (includeRows t P) j i then u i else 0) = 0 :=
      sum_eq_zero fun i hi => by simp [swap,includeRows,hi]
    rw [hz,add_zero]
    exact sum_congr rfl fun i hi => by simp [swap,includeRows,(mem_sdiff.mp hi).2]
  rw [price,hh,hv,add_assoc]
  rfl

lemma extend (ht : t ⊆ s)
    (h : pay u t * root (mass v l) ≤ K * (credit u s - credit u (s \ t)) * credit v l)
    (k : Works u v (s \ t) l) : Works u v s l := by
  obtain ⟨P,hP⟩ := k
  refine ⟨includeRows t P,?_⟩
  rw [include_price ht]
  linarith only [h,hP]

lemma fewer (ht : t ⊆ s) (he : t.Nonempty) : (s \ t).card < s.card := by
  rw [card_sdiff_of_subset ht]
  have h : 0 < t.card := card_pos.mpr he
  have h' := card_le_card ht
  omega

theorem finite_price (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (s : Finset I) (l : Finset J) :
    Works u v s l := by
  suffices h : ∀ n : ℕ, ∀ (s : Finset I) (l : Finset J), s.card + l.card ≤ n → Works u v s l from
    h _ _ _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s l hn
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact empty_works _ _ _
    rcases l.eq_empty_or_nonempty with rfl|hl
    · exact works_swap.mpr (empty_works _ _ _)
    rcases le_total ((total u s)^2 * mass v l) ((total v l)^2 * mass u s) with h|h
    · obtain ⟨t,ht,ht',he⟩ := select hu hv hs l h
      have hlt := fewer ht ht'
      exact extend ht he (ih ((s \ t).card + l.card) (by omega) _ _ le_rfl)
    · obtain ⟨t,ht,ht',he⟩ := select hv hu hl s h
      have hlt := fewer ht ht'
      exact works_swap.mpr (extend ht he (works_swap.mp
        (ih (s.card + (l \ t).card) (by omega) _ _ le_rfl)))

end CondensedAnalytic.LiquidTheory.Price
