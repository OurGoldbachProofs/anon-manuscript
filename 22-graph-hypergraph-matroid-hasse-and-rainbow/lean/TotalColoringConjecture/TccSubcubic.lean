import TotalColoringConjecture.TccKempe
import TotalColoringConjecture.TccResidual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G H J : SimpleGraph V} {S : V → Prop} {D : ℕ}

def crossing (G : SimpleGraph V) (S : V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((S x ∧ ¬ S y) ∨ (¬ S x ∧ S y))
  symm := ⟨fun _ _ h => ⟨h.1.symm,by have := h.2; tauto⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Stable (G : SimpleGraph V) (S : V → Prop) : Prop := ∀ ⦃x y⦄, G.Adj x y → S x → ¬ S y

theorem joinParts (p : Stable G S) {e : V → V → ℕ} {L : V → Finset ℕ}
    (q : EdgeProper (crossing G S) e)
    (w : ∀ ⦃x y⦄, (crossing G S).Adj x y → e x y < D ∧ e x y ∉ L x)
    (b : ∀ x c, c ∈ L x → c < D) (t : Residual (outside G S) D L) :
    Total G (D+2) := by
  classical
  obtain ⟨v,f,r,u,k⟩ := t
  let H := crossing G S
  let J := outside G S
  have rem : ∀ ⦃x y⦄, G.Adj x y → ¬ H.Adj x y → J.Adj x y := by
    intro x y a z
    exact ⟨a,fun s => z ⟨a,.inl ⟨s,p a s⟩⟩,fun s => z ⟨a,.inr ⟨p a.symm s,s⟩⟩⟩
  have avoid : ∀ x, v x ≠ D := by
    intro x
    rcases u x with h|h
    · omega
    · exact (b x _ h).ne
  have ne : ∀ ⦃x y z⦄, H.Adj x y → J.Adj x z → e x y ≠ f x z := by
    intro x y z h a g
    obtain ⟨s,l⟩ := w h
    rw [g] at s l
    rcases k a with j|j|j
    · omega
    · omega
    exact l j.1
  refine ⟨fun x => if S x then D else v x,fun x y => if H.Adj x y then e x y else f x y,
    ⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x y a
    by_cases c : H.Adj x y
    · simpa [c,c.symm] using q.sym c
    have l : ¬ H.Adj y x := fun z => c z.symm
    simpa [l,c] using r.sym (rem a c)
  · intro x y a
    by_cases h : S x
    · simp [h,p a h,(avoid y).symm]
    by_cases l : S y
    · simp [h,l,avoid x]
    simpa [h,l] using r.vert (show J.Adj x y from ⟨a,h,l⟩)
  · intro x y a
    by_cases c : H.Adj x y
    · obtain ⟨l,s⟩ := w c
      simp only [ite_eq_left c]
      split
      · exact l.ne'
      intro g
      rcases u x with j|j
      · omega
      exact s (g ▸ j)
    have j := rem a c
    simpa [c,j.2.1] using r.inc j
  · intro x y z a l g
    split at g <;> split at g
    · exact q.inj (by assumption) (by assumption) g
    · exact (ne (by assumption) (rem l (by assumption)) g).elim
    · exact (ne (by assumption) (rem a (by assumption)) g.symm).elim
    · exact r.inj (rem a (by assumption)) (rem l (by assumption)) g
  · intro x
    split
    · omega
    rcases u x with j|j
    · omega
    · have := b x _ j; omega
  intro x y a
  split
  · rename_i c; have := (w c).1; omega
  · rcases k (rem a (by assumption)) with j|j|j
    · omega
    · omega
    · have := b x _ j.1; omega

variable [Fintype V]

theorem splitDeg (G : SimpleGraph V) (S : V → Prop) (x : V) :
    deg (crossing G S) x + deg (outside G S) x ≤ deg G x := by
  classical
  have d : Disjoint (nb (crossing G S) x) (nb (outside G S) x) := by
    rw [Finset.disjoint_left]
    intro y u v
    have a := (memnb.mp u).2
    have b := (memnb.mp v).2
    tauto
  unfold deg
  rw [← Finset.card_union_of_disjoint d]
  apply Finset.card_le_card
  intro y a
  rcases Finset.mem_union.mp a with u|u <;> exact memnb.mpr (memnb.mp u).1

theorem stableRemainder (p : Stable G S) (d : ∀ x, deg G x ≤ D)
    (r : ∀ x, deg (outside G S) x ≤ 2)
    (w : ∀ x y, (outside G S).Adj x y → 2 ≤ deg (outside G S) x →
      2 ≤ deg (outside G S) y → deg (crossing G S) x + deg (crossing G S) y < D) :
    Total G (D+2) := by
  classical
  let H := crossing G S
  have split : Split H (fun x => decide (S x)) := by
    intro x y h
    rcases h.2 with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  have hd : ∀ x, deg H x + deg (outside G S) x ≤ D := fun x => (splitDeg G S x).trans (d x)
  obtain ⟨e,q,k⟩ := konig split (k := D) (fun x => (Nat.le_add_right _ _).trans (hd x))
  let U := fun x => (nb H x).image (e x)
  let L := fun x => Finset.range D \ U x
  have uc : ∀ x, (U x).card ≤ deg H x := fun _ => Finset.card_image_le
  have sub : ∀ x, U x ⊆ Finset.range D := by
    intro x c h
    obtain ⟨y,a,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (k (memnb.mp a))
  have b : ∀ x c, c ∈ L x → c < D := fun _ _ h => Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
  apply joinParts p q _ b
  · apply residual r _ b
    · intro x y a l m
      have z : deg H x + deg H y < D := w x y a l m
      obtain ⟨c,hc,t⟩ := chooseOutside (Finset.range D) (U x ∪ U y)
        (by rw [Finset.card_range]; exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add (uc x) (uc y))) z)
      exact ⟨c,Finset.mem_sdiff.mpr ⟨hc,fun g => t (Finset.mem_union_left _ g)⟩,
        Finset.mem_sdiff.mpr ⟨hc,fun g => t (Finset.mem_union_right _ g)⟩⟩
    · intro x
      unfold L
      rw [Finset.card_sdiff_of_subset (sub x),Finset.card_range]
      have := hd x
      have := uc x
      omega
  · intro x y h
    exact ⟨k h,fun t => (Finset.mem_sdiff.mp t).2
      (Finset.mem_image.mpr ⟨y,memnb.mpr h,rfl⟩)⟩

theorem stableDominating (G : SimpleGraph V) : ∃ S, Stable G S ∧
    ∀ x, ¬ S x → ∃ y, G.Adj x y ∧ S y := by
  classical
  let A := (Finset.univ : Finset (Finset V)).filter (fun s => Stable G (· ∈ s))
  have h : ∅ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ _ r => by simp at r⟩
  obtain ⟨s,a,b⟩ := Finset.exists_max_image A Finset.card ⟨∅,h⟩
  have p := (Finset.mem_filter.mp a).2
  refine ⟨(· ∈ s),p,?_⟩
  intro x u
  by_contra! t
  have z : insert x s ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro y v r c l
    rcases Finset.mem_insert.mp c with rfl|m <;> rcases Finset.mem_insert.mp l with q|w
    · exact r.ne q.symm
    · exact t _ r w
    · subst v; exact t _ r.symm m
    · exact p r m w
  have := b _ z
  rw [Finset.card_insert_of_notMem u] at this
  omega

theorem subcubic (d : ∀ x, deg G x ≤ 3) : Total G 5 := by
  obtain ⟨S,p,t⟩ := stableDominating G
  have hd := fun x => (splitDeg G S x).trans (d x)
  apply stableRemainder (D := 3) p d
  · intro x
    have h := hd x
    by_cases u : S x
    · have z : nb (outside G S) x = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun _ q => (memnb.mp q).2.1 u
      simp [deg,z]
    obtain ⟨y,a,b⟩ := t x u
    have := degPos (show (crossing G S).Adj x y from ⟨a,.inr ⟨u,b⟩⟩)
    omega
  intro x y _ a b
  have := hd x
  have := hd y
  omega

theorem rosenfeldVijayaditya [DecidableRel G.Adj] (d : G.maxDegree ≤ 3) : Total G 5 :=
  subcubic fun x => by rw [deg_eq]; exact (G.degree_le_maxDegree x).trans d

end TotalColoringConjecture
