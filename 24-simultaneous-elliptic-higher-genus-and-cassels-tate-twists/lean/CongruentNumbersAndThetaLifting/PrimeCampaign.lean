module
public import CongruentNumbersAndThetaLifting.PrimaryDescent
public import CongruentNumbersAndThetaLifting.TunnellReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

variable {P : ℕ → Prop} {X H : ℕ} {E : ℝ}

theorem prime_in_window (D : DedekindWindow P X H E) (width : 2*E < H) :
    ∃ p : ℕ, X < p ∧ p ≤ X+H ∧ p.Prime ∧ P p := by
  by_contra! hn
  have eq : ∑ p ∈ Finset.range (X+1), D.weight p =
      ∑ p ∈ Finset.range (X+H+1), D.weight p := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro p ha hb
    rw [Finset.mem_range] at ha hb
    by_contra he
    obtain ⟨hp,hp'⟩ := D.support p he
    exact hn p (by omega) (by omega) hp hp'
  linarith [D.left,D.right]

structure WindowProduct (X H : ℕ) (ps : List ℕ) : Prop where
  distinct : ps.Nodup
  good : ∀ p ∈ ps, X < p ∧ p ≤ X+H ∧ p.Prime

/-- The new prime either preserves the dimension or adds two directions.
The last equality concerns the radical of the pure pairing. -/
structure LocalStep (X H : ℕ) (S R : List ℕ → ℕ) (ps : List ℕ) (jump : ℕ) where
  condition : ℕ → Prop
  error : ℝ
  estimate : DedekindWindow condition X H error
  width : 2*error < H
  fresh : ∀ p, condition p → p ∉ ps
  residue : ∀ p, condition p → p%8 = 1
  localSize : ∀ p, X < p → p ≤ X+H → p.Prime → condition p →
    S (p::ps) = S ps * 2^jump
  radical : ∀ p, X < p → p ≤ X+H → p.Prime → condition p →
    (jump = 0 → S ps = 2) → R (p::ps) = R ps

theorem iterate_window {S R : List ℕ → ℕ} {j k : ℕ}
    (step : ∀ ps, WindowProduct X H ps → ps ≠ [] → ps.length < k →
      Nonempty (LocalStep X H S R ps j))
    (ps : List ℕ) (w : WindowProduct X H ps) (ne : ps ≠ []) (u : ℕ)
    (room : ps.length+u ≤ k) (small : j = 0 → S ps = 2) :
    ∃ qs, WindowProduct X H qs ∧ qs.length = ps.length+u ∧ qs.prod%8 = ps.prod%8 ∧
      S qs = S ps * 2^(j*u) ∧ R qs = R ps := by
  induction u with
  | zero => exact ⟨ps,w,by simp⟩
  | succ u ih =>
    obtain ⟨qs,hq,hl,hres,hs,hr⟩ := ih (by omega)
    obtain ⟨d⟩ := step qs hq (by
      intro e; rw [e,List.length_nil] at hl
      exact ne (List.length_eq_zero_iff.mp (by omega))) (by omega)
    obtain ⟨p,hp,hb,pr,cond⟩ := prime_in_window d.estimate d.width
    refine ⟨p::qs,⟨List.nodup_cons.mpr ⟨d.fresh p cond,hq.distinct⟩,?_⟩,?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨hp,hb,pr⟩
      exact hq.good _ h
    · simp [hl,Nat.add_assoc]
    · rw [List.prod_cons,Nat.mul_mod,d.residue p cond,hres,one_mul,Nat.mod_mod]
    · rw [d.localSize p hp hb pr cond,hs,Nat.mul_succ,pow_add,mul_assoc]
    · rw [d.radical p hp hb pr cond (fun h => by simp [hs,h,small h]),hr]

theorem size_campaign {S R : List ℕ → ℕ} {k t : ℕ}
    (pad : ∀ ps, WindowProduct X H ps → ps ≠ [] → ps.length < k →
      Nonempty (LocalStep X H S R ps 0))
    (grow : ∀ ps, WindowProduct X H ps → ps ≠ [] → ps.length < k →
      Nonempty (LocalStep X H S R ps 2))
    (ps : List ℕ) (w : WindowProduct X H ps) (ne : ps ≠ []) (room : ps.length+t ≤ k)
    (hS : S ps=2) (hR : R ps=2) :
    ∃ qs, WindowProduct X H qs ∧ qs.length=k ∧ qs.prod%8=ps.prod%8 ∧
      S qs=2^(2*t+1) ∧ R qs=2 := by
  obtain ⟨xs,hx,lx,rx,sx,tx⟩ := iterate_window pad ps w ne (k-ps.length-t) (by omega) (fun _ => hS)
  have pos : 0 < ps.length := List.length_pos_iff.mpr ne
  obtain ⟨ys,hy,ly,ry,sy,ty⟩ := iterate_window grow xs hx
    (List.length_pos_iff.mp (by omega)) t (by omega) (by simp)
  exact ⟨ys,hy,by omega,ry.trans rx,by rw [sy,sx,hS]; simp [pow_succ,mul_comm],ty.trans (tx.trans hR)⟩

theorem exact_odd_outcome {n t : ℕ} (hn : Squarefree n) (res : n%8=5 ∨ n%8=6 ∨ n%8=7)
    (B : StrongBSD n 0) (root : B.rootNumber = rightSign n)
    {V : Type} [AddCommGroup V] [Finite V]
    (D : @DescentData V B.Sha _ B.shaGroup B.rank)
    (sz : Nat.card V = 2^(2*t+1)) (rad : let _ := B.shaGroup; Nat.card D.ct.ker = 2) :
    let _ := B.shaGroup
    Congruent n ∧ B.rank=1 ∧
      Nonempty (AddCommGroup.primaryComponent B.Sha 2 ≃+ (Fin (2*t) → ZMod 2)) := by
  let := B.shaGroup
  have := B.finiteSha
  have e := five_six_seven hn res B root
  exact ⟨e.2.2,rank_one_primary D e.2.1 sz rad⟩

theorem exact_even_outcome {n : ℕ} (hn : 0 < n) (B : StrongBSD n 0)
    {V : Type} [AddCommGroup V] [Finite V]
    (D : @DescentData V B.Sha _ B.shaGroup B.rank) (sz : Nat.card V = 1) :
    let _ := B.shaGroup
    ¬Congruent n ∧ B.rank=0 ∧ AddSubgroup.torsionBy B.Sha 2 = ⊥ := by
  let := B.shaGroup
  have e := trivial_pure D sz
  exact ⟨fun h => by have := (rank_congruent hn B).mp h; omega,e⟩

#print axioms prime_in_window
#print axioms iterate_window
#print axioms size_campaign
#print axioms exact_odd_outcome
#print axioms exact_even_outcome

end CongruentNumbersAndThetaLifting
