module
public import InterlacingAndEntropy.MatchingWalkTree
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset Polynomial
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A S B : Finset V} {v : V}

/-- A union of connected components of the induced graph on S. -/
def ClosedPart (G : SimpleGraph V) (A S : Finset V) : Prop :=
  A ⊆ S ∧ ∀ a ∈ A, ∀ b ∈ S, G.Adj a b → b ∈ A

/-- A set of roots meeting every component. -/
def Covers (G : SimpleGraph V) (S B : Finset V) : Prop :=
  B ⊆ S ∧ ∀ A, ClosedPart G A S → A.Nonempty → ∃ v ∈ B, v ∈ A

omit [DecidableEq V] in
theorem ClosedPart.trans (ha : ClosedPart G A S) (hb : ClosedPart G B A) :
    ClosedPart G B S :=
  ⟨hb.1.trans ha.1,fun a h b h' e => hb.2 a h b (ha.2 _ (hb.1 h) _ h' e) e⟩

theorem ClosedPart.complement (h : ClosedPart G A S) : ClosedPart G (S \ A) S := by
  refine ⟨sdiff_subset,?_⟩
  intro a ha b hb e
  obtain ⟨hs, hn⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨hb,fun hh => hn (h.2 b hh a hs e.symm)⟩

theorem ClosedPart.drop (h : ClosedPart G A S) (v : V) :
    ClosedPart G (A.erase v) (S.erase v) := by
  refine ⟨erase_subset_erase v h.1,?_⟩
  intro a ha b hb e
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1,
    h.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) e⟩

omit [DecidableEq V] in
theorem ClosedPart.neighbors (h : ClosedPart G A S) (hv : v ∈ A) :
    nbr G S v = nbr G A v := by
  ext u
  rw [mem_nbr,mem_nbr]
  exact ⟨fun he => ⟨h.2 _ hv _ he.1 he.2,he.2⟩,fun he => ⟨h.1 he.1, he.2⟩⟩

theorem sdiff_drop (hv : v ∈ A) (S : Finset V) :
    S.erase v \ A.erase v = S \ A := by
  ext u
  by_cases hu : u = v <;> simp [hu,hv]

variable {R : Type} [CommRing R] (x : R)

theorem ClosedPart.factor (h : ClosedPart G A S) :
    value G S x = value G A x * value G (S \ A) x := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp
    have e₁ := ih _ (erase_ssubset (h.1 hv)) (h.drop v)
    have e₂ (u : V) (hu : u ∈ nbr G A v) :
        value G ((S.erase v).erase u) x =
          value G ((A.erase v).erase u) x * value G (S \ A) x := by
      rw [ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset (h.1 hv))) ((h.drop v).drop u),
        sdiff_drop (adjacent_mem G hu),sdiff_drop hv]
    rw [sdiff_drop hv] at e₁
    rw [deletion G (h.1 hv),deletion G hv,h.neighbors hv,e₁, sub_mul,sum_mul]
    rw [sum_congr rfl e₂,mul_assoc]

theorem ClosedPart.branch_eq (h : ClosedPart G A S) (hv : v ∈ A) :
    branch G S x v = branch G A x v := by
  induction S using Finset.strongInductionOn generalizing A v with
  | _ S ih =>
    have hc (u : V) (hu : u ∈ nbr G A v) :
        branch G (S.erase v) x u = branch G (A.erase v) x u :=
      ih _ (erase_ssubset (h.1 hv)) (h.drop v) (adjacent_mem G hu)
    have hp (T : Finset V) (hT : T ⊆ nbr G A v) :
        ∏ u ∈ T, (branch G (S.erase v) x u).1 = ∏ u ∈ T, (branch G (A.erase v) x u).1 :=
      prod_congr rfl fun u hu => congrArg Prod.fst (hc u (hT hu))
    have hq : ∑ u ∈ nbr G A v, (branch G (S.erase v) x u).2 *
        ∏ i ∈ (nbr G A v).erase u, (branch G (S.erase v) x i).1 =
        ∑ u ∈ nbr G A v, (branch G (A.erase v) x u).2 *
        ∏ i ∈ (nbr G A v).erase u, (branch G (A.erase v) x i).1 := by
      apply sum_congr rfl
      intro u hu
      rw [hc u hu,hp _ (erase_subset _ _)]
    rw [walk_step G (h.1 hv),walk_step G hv,h.neighbors hv]
    dsimp only
    rw [hq,hp _ (Subset.refl _)]

theorem Covers.restrict (h : Covers G S B) (ha : ClosedPart G A S) : Covers G A (B ∩ A) := by
  refine ⟨inter_subset_right,?_⟩
  intro C hc hne
  obtain ⟨v,hv,he⟩ := h.2 C (ha.trans hc) hne
  exact ⟨v,mem_inter.mpr ⟨hv,hc.1 he⟩,he⟩

theorem covers_after_drop (hv : v ∈ S)
    (hc : ∀ A, ClosedPart G A S → A.Nonempty → A = S) :
    Covers G (S.erase v) (nbr G S v) := by
  refine ⟨fun _ hu => adjacent_mem G hu,?_⟩
  intro A ha hne
  by_contra! hh
  have hs : ClosedPart G A S := by
    refine ⟨ha.1.trans (erase_subset _ _),?_⟩
    intro a h b hb e
    by_cases he : b = v
    · subst b
      exact False.elim (hh a ((mem_nbr G).mpr ⟨mem_of_mem_erase (ha.1 h),e.symm⟩) h)
    exact ha.2 a h b (Finset.mem_erase.mpr ⟨he,hb⟩) e
  exact notMem_erase _ _ (ha.1 ((hc A hs hne).symm ▸ hv))

theorem Covers.factor_forest (h : Covers G S B) (ha : ClosedPart G A S) :
    (∏ v ∈ B, (branch G S x v).1) =
      (∏ v ∈ B ∩ A, (branch G A x v).1) *
      (∏ v ∈ B ∩ (S \ A), (branch G (S \ A) x v).1) := by
  have hsub (v : V) (hv : v ∈ B) : v ∈ S := h.1 hv
  have hs : B ∩ (S \ A) = B \ A := by
    ext v
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,hsub _ t.1,t.2⟩⟩
  have hd : Disjoint (B \ A) (B ∩ A) :=
    disjoint_sdiff.symm.mono_right inter_subset_right
  have he : ∏ v ∈ B ∩ A, (branch G S x v).1 = ∏ v ∈ B ∩ A, (branch G A x v).1 :=
    prod_congr rfl fun v hv => congrArg Prod.fst (ha.branch_eq x (mem_inter.mp hv).2)
  have hf : ∏ v ∈ B \ A, (branch G S x v).1 =
      ∏ v ∈ B \ A, (branch G (S \ A) x v).1 := by
    refine prod_congr rfl fun v hv => congrArg Prod.fst (ha.complement.branch_eq x ?_)
    rw [← hs] at hv
    exact (mem_inter.mp hv).2
  conv_lhs => rw [← sdiff_union_inter B A, prod_union hd]
  rw [hs,he,hf,mul_comm]

/-- Godsil divisibility with an arbitrary set of starting vertices
meeting every component, including disconnected graphs. -/
theorem Covers.divides [IsDomain R] (h : Covers G S B) :
    poly (R := R) G S ∣ ∏ v ∈ B, (branch G S X v).1 := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [poly]
    by_cases hc : ∀ A, ClosedPart G A S → A.Nonempty → A = S
    · have hS : ClosedPart G S S := ⟨Subset.refl _,fun _ _ _ hb _ => hb⟩
      obtain ⟨v,hvb,hv⟩ := h.2 _ hS hne
      apply dvd_trans _ (dvd_prod_of_mem _ hvb)
      obtain ⟨q,hq⟩ := ih _ (erase_ssubset hv) (covers_after_drop hv hc)
      have he : (branch G S (X : R[X]) v).2 = poly G (S.erase v) * q := by
        rw [walk_step G hv]
        exact hq
      refine ⟨q, mul_right_cancel₀ (monic_degree G (S.erase v)).1.ne_zero ?_⟩
      rw [poly,poly,cross_tree G hv,he,poly]
      ring
    · push Not at hc
      obtain ⟨A,ha,hne',hne''⟩ := hc
      have ha' : A ⊂ S := ⟨ha.1,fun ht => hne'' (Subset.antisymm ha.1 ht)⟩
      have hs : S \ A ⊂ S := by
        obtain ⟨a,hv⟩ := hne'
        exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨a,ha.1 hv,by simp [hv]⟩
      rw [h.factor_forest X ha,poly,ha.factor]
      exact mul_dvd_mul (ih _ ha' (h.restrict ha)) (ih _ hs (h.restrict ha.complement))

theorem godsil [IsDomain R] (hv : v ∈ S)
    (hc : ∀ A, ClosedPart G A S → A.Nonempty → A = S) :
    poly (R := R) G S ∣ (treeValues X (walks G S v hv)).1 := by
  have h : Covers G S {v} := by
    refine ⟨singleton_subset_iff.mpr hv,fun A ha hne => ⟨v,mem_singleton_self _,?_⟩⟩
    rwa [hc _ ha hne]
  simpa [branch,hv] using h.divides (R := R)

omit [DecidableEq V] in
theorem connected_cover [Fintype V] (hc : G.Connected) (A : Finset V)
    (ha : ClosedPart G A univ) (hne : A.Nonempty) : A = univ := by
  obtain ⟨v,hv⟩ := hne
  have path {x y : V} (p : G.Walk x y) (hx : x ∈ A) : y ∈ A := by
    induction p with
    | nil => exact hx
    | cons h _ ih => exact ih (ha.2 _ hx _ (mem_univ _) h)
  apply eq_univ_of_forall
  intro y
  obtain ⟨p⟩ := hc v y
  exact path p hv

theorem godsil_connected [IsDomain R] [Fintype V] (hc : G.Connected) (v : V) :
    poly (R := R) G univ ∣ (treeValues X (walks G univ v (mem_univ _))).1 :=
  godsil (mem_univ _) (connected_cover hc)

theorem tree_map {K : Type} [CommRing K] (f : R →+* K) (T : WalkTree V) :
    Prod.map f f (treeValues x T) = treeValues (f x) T := by
  induction T with
  | node v S c ih =>
    let p := fun u => if h : u ∈ S then treeValues x (c u h) else (1,1)
    let q := fun u => if h : u ∈ S then treeValues (f x) (c u h) else (1,1)
    have he (u : V) : Prod.map f f (p u) = q u := by
      by_cases h : u ∈ S
      · simpa only [p,q,dite_eq_left h] using ih u h
      · simp [p,q,h]
    have hp (u : V) : f (p u).1 = (q u).1 := congrArg Prod.fst (he u)
    have hq (u : V) : f (p u).2 = (q u).2 := congrArg Prod.snd (he u)
    change (f (x * (∏ u ∈ S, (p u).1) - ∑ u ∈ S, (p u).2 * ∏ i ∈ S.erase u, (p i).1),
      f (∏ u ∈ S, (p u).1)) = (f x * (∏ u ∈ S, (q u).1) -
      ∑ u ∈ S, (q u).2 * ∏ i ∈ S.erase u, (q i).1, ∏ u ∈ S, (q u).1)
    simp only [map_sub,map_sum,map_prod,map_mul,hp,hq]

/-- Every matching root occurs on one of the self-avoiding walk trees.
Taking all starts handles disconnected graphs automatically. -/
theorem tree_witness {z : ℂ} (h : (poly G S).IsRoot z) :
    ∃ v, ∃ hv : v ∈ S, (treeValues z (walks G S v hv)).1 = 0 := by
  have hc : Covers G S S := by
    refine ⟨Subset.refl _, ?_⟩
    rintro A ha ⟨v,hv⟩
    exact ⟨v,ha.1 hv,hv⟩
  obtain ⟨p,hp⟩ := hc.divides (R := ℂ)
  have he := congrArg (Polynomial.evalRingHom z) hp
  rw [map_prod,map_mul,show evalRingHom z (poly G S) = 0 from h,zero_mul] at he
  obtain ⟨v,hv,he⟩ := prod_eq_zero_iff.mp he
  refine ⟨v,hv,?_⟩
  rw [branch,dite_eq_left hv] at he
  have hm := congrArg Prod.fst (tree_map X (Polynomial.evalRingHom z) (walks G S v hv))
  rw [show evalRingHom z X = z from eval_X] at hm
  exact hm.symm.trans he

theorem heilmann_lieb_tree {d : ℕ} {z : ℂ} (hd : ∀ v ∈ S, (nbr G S v).card ≤ d)
    (h : (poly G S).IsRoot z) : ‖z‖ ≤ radius d := by
  obtain ⟨v,hv,he⟩ := tree_witness h
  exact tree_bound _ (bounded_walks G d S v hv 0 hd (by simpa using hd v hv)) he

end InterlacingAndEntropy.Matching
