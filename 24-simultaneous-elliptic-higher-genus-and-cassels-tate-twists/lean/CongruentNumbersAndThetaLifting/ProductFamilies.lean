module
public import CongruentNumbersAndThetaLifting.PrimeCampaign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

variable {X H f j t : ℕ} {S R : List ℕ → ℕ} {ps : List ℕ}

theorem distinct_prime_product (qs : List ℕ) (nd : qs.Nodup)
    (pr : ∀ p ∈ qs, Nat.Prime p) :
    Squarefree qs.prod ∧ qs.prod.primeFactors.card = qs.length := by
  have h : qs.prod.primeFactors = qs.toFinset := by
    have eq : (∏ p ∈ qs.toFinset, p) = qs.prod := by
      simpa using List.prod_toFinset (fun p => p) nd
    rw [← eq]
    exact Nat.primeFactors_prod fun p hp => pr p (List.mem_toFinset.mp hp)
  have b := Nat.squarefree_prod_primeFactors qs.prod
  rw [h] at b
  have eq : (∏ p ∈ qs.toFinset, p) = qs.prod := by
    simpa using List.prod_toFinset (fun p => p) nd
  rw [eq] at b
  exact ⟨b,by rw [h,List.toFinset_card_of_nodup nd]⟩

theorem product_count (large : 2 ≤ X) (fixed : f = 1 ∨ f = 2)
    (w : WindowProduct X H ps) :
    Squarefree (f*ps.prod) ∧ (f*ps.prod).primeFactors.card = ps.length + (f-1) := by
  have pr : ∀ p ∈ ps, Nat.Prime p := fun p hp => (w.good p hp).2.2
  rcases fixed with rfl|rfl
  · simpa using distinct_prime_product ps w.distinct pr
  · have ne : 2 ∉ ps := fun h => (w.good 2 h).1.not_ge large
    have aux := distinct_prime_product (2::ps) (List.nodup_cons.mpr ⟨ne,w.distinct⟩)
      (by simp [Nat.prime_two]; exact pr)
    simpa using aux

/-- Arithmetic interpretation of the two sizes on a terminal product. -/
structure Interpretation (n a b : ℕ) (B : StrongBSD n 0) where
  V : Type
  group : AddCommGroup V
  finite : Finite V
  data : @DescentData V B.Sha group B.shaGroup B.rank
  order : Nat.card V = a
  radical : let _ := group; let _ := B.shaGroup; Nat.card data.ct.ker = b

def interiorSteps (X H : ℕ) (S R : List ℕ → ℕ) (j jump : ℕ) : Prop :=
  ∀ qs, WindowProduct X H qs → qs ≠ [] → qs.length < j →
    Nonempty (LocalStep X H S R qs jump)

theorem odd_products (large : 2 ≤ X) (fixed : f = 1 ∨ f = 2)
    (pad : interiorSteps X H S R j 0) (grow : interiorSteps X H S R j 2)
    (w : WindowProduct X H ps) (ne : ps ≠ []) (room : ps.length+t ≤ j)
    (start : S ps=2) (rad : R ps=2)
    (res : (f*ps.prod)%8=5 ∨ (f*ps.prod)%8=6 ∨ (f*ps.prod)%8=7)
    (B : ∀ n : ℕ, StrongBSD n 0)
    (sign : ∀ n, Squarefree n → (B n).rootNumber = rightSign n)
    (model : ∀ qs, WindowProduct X H qs → qs.length=j →
      Interpretation (f*qs.prod) (S qs) (R qs) (B (f*qs.prod))) :
    ∃ qs, WindowProduct X H qs ∧ qs.length=j ∧
      let n := f*qs.prod
      let _ := (B n).shaGroup
      Squarefree n ∧ n.primeFactors.card=j+(f-1) ∧ n%8=(f*ps.prod)%8 ∧
      Congruent n ∧ (B n).rank=1 ∧
      Nonempty (AddCommGroup.primaryComponent (B n).Sha 2 ≃+ (Fin (2*t) → ZMod 2)) := by
  obtain ⟨qs,wq,lq,rq,sq,hq⟩ := size_campaign pad grow ps w ne room start rad
  obtain ⟨sf,card⟩ := product_count large fixed wq
  have eq : (f*qs.prod)%8 = (f*ps.prod)%8 := by rw [Nat.mul_mod,rq,← Nat.mul_mod]
  rw [← eq] at res
  let I := model qs wq lq
  let _ := I.group
  have := I.finite
  exact ⟨qs,wq,lq,sf,card.trans (by rw [lq]),eq,
    exact_odd_outcome sf res (B _) (sign _ sf) I.data (I.order.trans sq) (I.radical.trans hq)⟩

theorem even_products (large : 2 ≤ X) (fixed : f = 1 ∨ f = 2)
    (pad : interiorSteps X H S R j 0)
    (w : WindowProduct X H ps) (ne : ps ≠ []) (room : ps.length ≤ j)
    (start : S ps=1) (B : ∀ n : ℕ, StrongBSD n 0)
    (model : ∀ qs, WindowProduct X H qs → qs.length=j →
      Interpretation (f*qs.prod) (S qs) (R qs) (B (f*qs.prod))) :
    ∃ qs, WindowProduct X H qs ∧ qs.length=j ∧
      let n := f*qs.prod
      let _ := (B n).shaGroup
      Squarefree n ∧ n.primeFactors.card=j+(f-1) ∧ n%8=(f*ps.prod)%8 ∧
      ¬ Congruent n ∧ (B n).rank=0 ∧ AddSubgroup.torsionBy (B n).Sha 2 = ⊥ := by
  have aux (xs) (wx : WindowProduct X H xs) (nx : xs ≠ []) (lx : xs.length < j) :
      Nonempty (LocalStep X H (fun l => 2*S l) (fun _ => 0) xs 0) := by
    obtain ⟨d⟩ := pad xs wx nx lx
    exact ⟨⟨d.condition,d.error,d.estimate,d.width,d.fresh,d.residue,
      fun p a b c e => by rw [d.localSize p a b c e,mul_assoc],fun _ _ _ _ _ _ => rfl⟩⟩
  obtain ⟨qs,wq,lq,rq,sq,_⟩ :=
    iterate_window aux ps w ne (j-ps.length) (by omega) (by simp [start])
  have l : qs.length=j := by omega
  have hq : S qs = 1 := by simpa [start] using sq
  obtain ⟨sf,card⟩ := product_count large fixed wq
  let I := model qs wq l
  let _ := I.group
  have := I.finite
  exact ⟨qs,wq,l,sf,card.trans (by rw [l]),by rw [Nat.mul_mod,rq,← Nat.mul_mod],
    exact_even_outcome (Nat.pos_of_ne_zero sf.ne_zero) (B _) I.data (I.order.trans hq)⟩

#print axioms distinct_prime_product
#print axioms product_count
#print axioms odd_products
#print axioms even_products

end CongruentNumbersAndThetaLifting
