module

public import HadwigerSevenColoringAndMinorSystems.HscDoubleStar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V W : Type} {G : SimpleGraph V}

def Close (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

/-- Cut formulation. Two different cross edges with the ends on each side
within a common closed star give a cycle of length between three and six. -/
def GirthSeven (G : SimpleGraph V) : Prop :=
  ∀ (P : V → Prop) (a b x y u v : V), P a → ¬P b → P x → ¬P y → P u → ¬P v →
    Close G a x → Close G b y → Close G a u → Close G b v →
    G.Adj x y → G.Adj u v → x = u ∧ y = v

theorem short_induced (h : GirthSeven G) (s : Set V) : GirthSeven (G.induce s) := by
  intro P a b x y u v pa pb px py pu pv ax by' au bv xy uv
  let Q := fun z => ∃ hz : z ∈ s, P ⟨z, hz⟩
  have up : ∀ i : ↥s, P i → Q i.val := fun i hi => ⟨i.property, hi⟩
  have dn : ∀ i : ↥s, ¬P i → ¬Q i.val := by
    rintro i hi ⟨_, p⟩
    exact hi p
  have lift : ∀ {i j : ↥s}, Close (G.induce s) i j → Close G i.val j.val :=
    fun {_ _} c => c.imp (congrArg Subtype.val) SimpleGraph.induce_adj.mp
  obtain ⟨e, e'⟩ := h Q _ _ _ _ _ _ (up a pa) (dn b pb) (up x px) (dn y py)
    (up u pu) (dn v pv) (lift ax) (lift by') (lift au) (lift bv) xy uv
  exact ⟨Subtype.ext e, Subtype.ext e'⟩

theorem no_triangle_short (h : GirthSeven G) {a x y : V}
    (e : G.Adj x y) (ax : Close G a x) (ay : Close G a y) : x = a ∨ y = a := by
  by_cases xa : x = a
  · exact .inl xa
  by_cases ya : y = a
  · exact .inr ya
  have sy := ay.resolve_left (Ne.symm ya)
  have bad := h (fun z => z ≠ y) a y x y a y sy.ne (fun p => p rfl)
    e.ne (fun p => p rfl) sy.ne (fun p => p rfl) ax (.inl rfl) (.inl rfl) (.inl rfl) e sy
  exact .inl bad.1

def Dominates (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x, ∃ a ∈ s, Close G a x

theorem small_dominator [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ∀ x, ∃ y, G.Adj x y) : ∃ s : Finset V, Dominates G s ∧ 2 * s.card ≤ Fintype.card V := by
  classical
  let D := (Finset.univ : Finset (Finset V)).filter (Dominates G)
  have ne : D.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun x => ⟨x, Finset.mem_univ _, .inl rfl⟩⟩⟩
  obtain ⟨s, hs, lo⟩ := Finset.exists_min_image D Finset.card ne
  have dom := (Finset.mem_filter.mp hs).2
  have other : Dominates G sᶜ := by
    intro x
    by_cases hx : x ∈ s
    · by_contra bad
      obtain ⟨z, xz⟩ := h x
      have inside : ∀ t, G.Adj x t → t ∈ s :=
        fun t e => Classical.byContradiction fun hn => bad ⟨t, Finset.mem_compl.mpr hn, .inr e.symm⟩
      have smaller : Dominates G (s.erase x) := by
        intro y
        obtain ⟨w, hw, e⟩ := dom y
        by_cases wx : w = x
        · subst w
          rcases e with eq | adj
          · subst y
            exact ⟨z, Finset.mem_erase.mpr ⟨xz.ne', inside z xz⟩, .inr xz.symm⟩
          exact ⟨y, Finset.mem_erase.mpr ⟨adj.ne', inside y adj⟩, .inl rfl⟩
        exact ⟨w, Finset.mem_erase.mpr ⟨wx, hw⟩, e⟩
      exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hx))
        (lo _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, smaller⟩))
    exact ⟨x, Finset.mem_compl.mpr hx, .inl rfl⟩
  have m := lo _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, other⟩)
  rw [Finset.card_compl] at m
  exact ⟨s, dom, by omega⟩

structure Stars (G : SimpleGraph V) (W : Type) where
  f : V → W
  r : W → V
  fixed : ∀ i, f (r i) = i
  close : ∀ x, Close G (r (f x)) x

theorem dom_stars {s : Finset V} (h : Dominates G s) : Nonempty (Stars G ↥s) := by
  classical
  choose a ha ca using h
  let f : V → ↥s := fun x => if hx : x ∈ s then ⟨x, hx⟩ else ⟨a x, ha x⟩
  refine ⟨⟨f, Subtype.val, ?_, ?_⟩⟩
  · intro i
    simp [f, i.property]
  · intro x
    by_cases hx : x ∈ s
    · simp [f, hx, Close]
    simpa [f, hx] using ca x

theorem star_minor (S : Stars G W) : IsMinor (quotientGraph G S.f) G := by
  apply contraction_minor S.f (fun i => ⟨S.r i, S.fixed i⟩)
  exact star_connected S.f S.r S.fixed fun x => (S.close x).imp Eq.symm id

theorem cross_unique (h : GirthSeven G) (S : Stars G W) {x y u v : V}
    (ne : S.f x ≠ S.f y) (l : S.f x = S.f u) (r : S.f y = S.f v)
    (e : G.Adj x y) (e' : G.Adj u v) : x = u ∧ y = v := by
  apply h (fun z => S.f z = S.f x) (S.r (S.f x)) (S.r (S.f y)) x y u v
    (S.fixed _) (by rw [S.fixed]; exact ne.symm) rfl ne.symm l.symm
    (fun bad => ne (bad.symm.trans r.symm)) (S.close _) (S.close _) _ _ e e'
  · rw [l]
    exact S.close _
  rw [r]
  exact S.close _

theorem star_edge_count [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (h : GirthSeven G) (S : Stars G W) [DecidableRel (quotientGraph G S.f).Adj] :
    G.edgeFinset.card + Fintype.card W ≤
      (quotientGraph G S.f).edgeFinset.card + Fintype.card V := by
  classical
  let root := (Finset.univ : Finset W).image S.r
  have rootCard : root.card = Fintype.card W := by
    rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective S.fixed), Finset.card_univ]
  have leaf : ∀ x, x ≠ S.r (S.f x) → x ∈ rootᶜ := by
    intro x ne
    apply Finset.mem_compl.mpr
    intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ne (by rw [S.fixed])
  let Q := quotientGraph G S.f
  let T := (↥rootᶜ × Bool) ⊕ Q.Dart
  let back : T → V × V
    | .inl (x, false) => (x.val, S.r (S.f x.val))
    | .inl (y, true) => (S.r (S.f y.val), y.val)
    | .inr d => (Classical.choose d.adj.2, Classical.choose (Classical.choose_spec d.adj.2))
  have encode : ∀ d : G.Dart, ∃ t : T, back t = d.toProd := by
    rintro ⟨⟨x,y⟩, e⟩
    change G.Adj x y at e
    by_cases eq : S.f x = S.f y
    · have cy := S.close y
      rw [← eq] at cy
      rcases no_triangle_short h e (S.close x) cy with hx | hy
      · have hx' : S.r (S.f y) = x := by rw [← eq]; exact hx.symm
        exact ⟨.inl (⟨y, leaf _ (fun he => e.ne (he.trans hx').symm)⟩, true),
          Prod.ext hx' rfl⟩
      exact ⟨.inl (⟨x, leaf _ (fun he => e.ne (he.trans hy.symm))⟩, false),
        Prod.ext rfl hy.symm⟩
    let d : Q.Dart := ⟨(S.f x, S.f y), eq, x, y, rfl, rfl, e⟩
    have w := Classical.choose_spec (Classical.choose_spec d.adj.2)
    have c := cross_unique h S eq w.1.symm w.2.1.symm e w.2.2
    exact ⟨.inr d, Prod.ext c.1.symm c.2.symm⟩
  choose g hg using encode
  have inj : Function.Injective g :=
    fun a b e => SimpleGraph.Dart.ext a b ((hg a).symm.trans ((congrArg back e).trans (hg b)))
  have bound := Fintype.card_le_of_injective _ inj
  unfold T Q at bound
  rw [SimpleGraph.dart_card_eq_twice_card_edges, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_coe, Finset.card_compl, rootCard,
    SimpleGraph.dart_card_eq_twice_card_edges] at bound
  have le := Fintype.card_le_of_injective _ (Function.LeftInverse.injective S.fixed)
  omega


theorem mader_strict [Fintype V] [DecidableRel G.Adj] (m : MaderSeven) (free : Excludes G 7)
    (pos : 0 < Fintype.card V) : G.edgeFinset.card < 5 * Fintype.card V := by
  by_cases big : 7 ≤ Fintype.card V
  · have := m _ G free big
    omega
  have deg : ∀ x ∈ (Finset.univ : Finset V), G.degree x ≤ 5 := by
    intro x _
    have := SimpleGraph.degree_lt_card_verts (G := G) x
    omega
  have bound := Finset.sum_le_card_nsmul Finset.univ (fun x => G.degree x) 5 deg
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.card_univ, smul_eq_mul] at bound
  omega

theorem star_density [Fintype V] [DecidableRel G.Adj] (m : MaderSeven) (free : Excludes G 7)
    (h : GirthSeven G) (hv : Nonempty V) (noiso : ∀ x, ∃ y, G.Adj x y) :
    G.edgeFinset.card < 3 * Fintype.card V := by
  classical
  obtain ⟨s, hs, small⟩ := small_dominator G noiso
  obtain ⟨S⟩ := dom_stars hs
  have positive : 0 < Fintype.card ↥s :=
    Fintype.card_pos_iff.mpr (hv.map S.f)
  have cap := mader_strict m (exclusion_mono free (star_minor S)) positive
  have count := star_edge_count h S
  rw [Fintype.card_coe] at cap
  rw [Fintype.card_coe] at count
  omega

theorem girth_seven_degenerate [DecidableRel G.Adj] (m : MaderSeven) (free : Excludes G 7)
    (h : GirthSeven G) (s : Finset V) : Degenerate G s 5 := by
  intro t _ nonempty
  by_contra bad
  push Not at bad
  have floor : ∀ x ∈ t, 6 ≤ (near G t x).card := bad
  have noiso : ∀ x : ↥t, ∃ y, (G.induce (t : Set V)).Adj x y := by
    intro x
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ((show 0 < 6 by decide).trans_le (floor x.val x.property))
    exact ⟨⟨y, (near_mem.mp hy).1⟩, (near_mem.mp hy).2⟩
  obtain ⟨x, hx⟩ := nonempty
  have cap := star_density m (exclusion_mono free (induced_minor G t))
    (short_induced h _) ⟨⟨x,hx⟩⟩ noiso
  change edgeCount G t < 3 * Fintype.card ↥t at cap
  rw [Fintype.card_coe] at cap
  have lower := degree_floor floor
  omega

theorem girth_seven_six [Fintype V] (m : MaderSeven) (free : Excludes G 7)
    (h : GirthSeven G) : G.Colorable 6 := by
  classical
  exact paint_univ.mp (degenerate_color (girth_seven_degenerate m free h _))

/-- Exact ledger for a maximum matching, with all counts in natural numbers.
The loss variable counts the parallel edges removed after contracting the matching. -/
theorem critical_loss {n e d q s r m loss after : ℕ}
    (defect : q = d + s) (cuts : 6*q ≤ r) (ends : r + 6*(n-s) ≤ 2*e)
    (ky : 10*n ≤ 3*e + 7) (matching : 2*m + d = n)
    (loss_eq : after + m + loss = e) (cap : after + 15 ≤ 5*(n-m)) :
    n + 128 ≤ 9*loss ∧ d + 15 ≤ loss := by
  omega

theorem short_cycle_barrier {n e d q s r m cycles after : ℕ}
    (defect : q = d + s) (cuts : 6*q ≤ r) (ends : r + 6*(n-s) ≤ 2*e)
    (ky : 10*n ≤ 3*e + 7) (matching : 2*m + d = n)
    (contract : e ≤ after + m + cycles) (cap : after + 15 ≤ 5*(n-m)) :
    n + 128 ≤ 9*cycles := by
  omega

theorem deletion_budget {n d e outside internal missing : ℕ} (small : d ≤ n)
    (upper : e + 15 ≤ 5*n) (mass : 9*(n-d)+internal ≤ outside+e+missing) :
    4*(n-d)+15+internal ≤ outside+5*d+missing := by
  omega

theorem trace_gap {external saved : ℕ} (out : external = 7) (gain : saved = 2) :
    7 + saved = external + 2 ∧ 6 + saved = external + 1 := by
  omega

end HadwigerSevenColoringAndMinorSystems
