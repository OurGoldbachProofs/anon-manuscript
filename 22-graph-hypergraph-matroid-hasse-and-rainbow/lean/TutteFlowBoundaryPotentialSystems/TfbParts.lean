import TutteFlowBoundaryPotentialSystems.TfbBundles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block

variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {K : ℕ}

variable [Fintype V] [DecidableEq E] {I : Type} (R : Region G X K) (p : ↥(high G X) → I)

noncomputable def part (i : I) : Finset V := by
  classical
  exact X.filter (fun v => (∃ w : ↥(high G X), w.val = v ∧ p w = i) ∨
    ∃ s : ↥(low G X), s.val = v ∧ ∀ e, p (nb R s e) = i)

theorem sub (i : I) : part R p i ⊆ X := by
  classical
  exact Finset.filter_subset _ _

theorem high_in (v : ↥(high G X)) (i : I) : v.val ∈ part R p i ↔ p v = i := by
  classical
  simp only [part,Finset.mem_filter]
  constructor
  · rintro ⟨_,⟨w,h,eq⟩|⟨s,h,_⟩⟩
    · rwa [← (Subtype.ext h : w = v)]
    · have := (low_mem.mp s.property).2
      have := (high_mem.mp v.property).2
      grind
  · exact fun h => ⟨(high_mem.mp v.property).1,Or.inl ⟨v,rfl,h⟩⟩

theorem low_in (s : ↥(low G X)) (i : I) :
    s.val ∈ part R p i ↔ ∀ e, p (nb R s e) = i := by
  classical
  simp only [part,Finset.mem_filter]
  constructor
  · rintro ⟨_,⟨w,h,_⟩|⟨u,h,eq⟩⟩
    · have := (low_mem.mp s.property).2
      have := (high_mem.mp w.property).2
      grind
    · rwa [← (Subtype.ext h : u = s)]
  · exact fun h => ⟨(low_mem.mp s.property).1,Or.inr ⟨s,rfl,h⟩⟩

theorem unique_part {i j : I} {v : V} (hi : v ∈ part R p i) (hj : v ∈ part R p j) :
    i = j := by
  have h := sub R p i hi
  by_cases a : 5 ≤ deg G v
  · let w : ↥(high G X) := ⟨v,high_mem.mpr ⟨h,a⟩⟩
    exact ((high_in R p w i).mp hi).symm.trans ((high_in R p w j).mp hj)
  have d := R.mind v h
  let s : ↥(low G X) := ⟨v,low_mem.mpr ⟨h,by omega⟩⟩
  obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) d)
  exact ((low_in R p s i).mp hi ⟨e,he⟩).symm.trans ((low_in R p s j).mp hj ⟨e,he⟩)

def exceptional (i : I) : Prop :=
  (spanEdges G (part R p i)).Nonempty ∧
  ¬(spanEdges G (part R p i)ᶜ \ spanEdges G Xᶜ).Nonempty

theorem covers {i : I} (h : exceptional R p i) {e : E}
    (he : e ∈ spanEdges G X ∨ e ∈ rim G X) :
    G.src e ∈ part R p i ∨ G.tgt e ∈ part R p i := by
  by_contra hn
  apply h.2
  refine ⟨e,?_⟩
  simp only [inner,border,Finset.mem_sdiff,Finset.mem_compl] at he ⊢
  grind

theorem unique_exception {i j : I} (hi : exceptional R p i) (hj : exceptional R p j) :
    i = j := by
  obtain ⟨e,he⟩ := hi.1
  rcases covers R p hj (.inl (inner_mono (sub R p i) he)) with a | a
  · exact unique_part R p (inner.mp he).1 a
  · exact unique_part R p (inner.mp he).2.1 a

noncomputable def rate (i : I) : ℚ := by
  classical
  exact if exceptional R p i then 0 else 58140 / (rim G (part R p i)).card

theorem rate_off {i : I} (h : exceptional R p i) : rate R p i = 0 := by simp [rate,h]

theorem rate_pos (i : I) : 0 ≤ rate R p i := by
  unfold rate
  split
  · exact le_rfl
  · positivity

variable [Fintype I]

structure Many (p : ↥(high G X) → I) : Prop where
  onto : Function.Surjective p
  size : 2 ≤ Fintype.card I

theorem strict (P : Many p) (i : I) : part R p i ⊂ X := by
  refine ⟨sub R p i,?_⟩
  intro h
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp P.size
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨v,rfl⟩ := P.onto j
  exact hj ((high_in R p v i).mp (h (high_mem.mp v.property).1))

theorem rim_bound (P : Many p) (v : ↥(high G X)) (ok : ¬exceptional R p (p v)) :
    min K (deg G v) ≤ (rim G (part R p (p v))).card := by
  by_cases h : (spanEdges G (part R p (p v))).Nonempty
  · have hz := not_not.mp fun hn => ok ⟨h,hn⟩
    exact (min_le_left _ _).trans (R.large _ (strict R p P _) h hz)
  · exact (min_le_right _ _).trans (Finset.card_le_card (apart h ((high_in R p v _).mpr rfl)))

theorem rate_cap (P : Many p) (v : ↥(high G X)) {n : ℕ} (hn : 0 < n)
    (n20 : n ≤ K) (hd : n ≤ deg G v) : rate R p (p v) ≤ 58140 / (n : ℚ) := by
  by_cases ex : exceptional R p (p v)
  · rw [rate_off R p ex]
    positivity
  have h := (le_min n20 hd).trans (rim_bound R p P v ex)
  simp only [rate,ex,↓reduceIte]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h)

theorem rate_total (P : Many p) (i : I) (ok : ¬exceptional R p i) :
    ((rim G (part R p i)).card : ℚ) * rate R p i = 58140 := by
  obtain ⟨v,rfl⟩ := P.onto i
  have m := rim_bound R p P v ok
  have := R.level
  have d := (high_mem.mp v.property).2
  have h : 0 < (rim G (part R p (p v))).card := lt_of_lt_of_le (by omega) m
  simp only [rate,ok,↓reduceIte]
  field_simp

end Tfb.Block
