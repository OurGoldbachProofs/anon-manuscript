module

public import HadwigerSevenColoringAndMinorSystems.HscSampling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V W : Type} {G : SimpleGraph V}

/-- A cut description of the absence of cycles of lengths four through six.
For distinct crossings the sum of the two within-star path lengths is at most one. -/
def NoMiddle (G : SimpleGraph V) : Prop :=
  ∀ (P : V → Prop) (a b x y u v : V), P a → ¬P b → P x → ¬P y → P u → ¬P v →
    Close G a x → Close G b y → Close G a u → Close G b v →
    G.Adj x y → G.Adj u v →
      (x = u ∧ y = v) ∨ (x = u ∧ (y = b ∨ v = b)) ∨ (y = v ∧ (x = a ∨ u = a))

theorem middle_induced (h : NoMiddle G) (s : Set V) : NoMiddle (G.induce s) := by
  intro P a b x y u v pa pb px py pu pv ax by' au bv xy uv
  let Q := fun z => ∃ hz : z ∈ s, P ⟨z, hz⟩
  have up : ∀ i : ↥s, P i → Q i.val := fun i hi => ⟨i.property, hi⟩
  have dn : ∀ i : ↥s, ¬P i → ¬Q i.val := by
    rintro i hi ⟨_, p⟩
    exact hi p
  have lift : ∀ {i j : ↥s}, Close (G.induce s) i j → Close G i.val j.val :=
    fun {_ _} c => c.imp (congrArg Subtype.val) SimpleGraph.induce_adj.mp
  simpa only [Subtype.val_inj] using
    h Q _ _ _ _ _ _ (up a pa) (dn b pb) (up x px) (dn y py) (up u pu) (dn v pv)
      (lift ax) (lift by') (lift au) (lift bv) xy uv

theorem one_third (h : NoMiddle G) {x a y z : V} (ne : a ≠ x)
    (xy : G.Adj x y) (ay : G.Adj a y) (xz : G.Adj x z) (az : G.Adj a z) : y = z := by
  have r := h (fun w => w ≠ x) a x y x z x ne (fun p => p rfl)
    xy.ne' (fun p => p rfl) xz.ne' (fun p => p rfl)
    (.inr ay) (.inl rfl) (.inr az) (.inl rfl) xy.symm xz.symm
  exact r.elim And.left fun e => e.elim And.left
    fun w => False.elim (w.2.elim ay.ne' az.ne')

def Extra (S : Stars G W) (x y : V) : Prop :=
  x ≠ S.r (S.f x) ∧ G.Adj (S.r (S.f x)) y

def Retained (S : Stars G W) (x y : V) : Prop :=
  G.Adj x y ∧ ¬Extra S x y ∧ ¬Extra S y x

theorem single_cross (h : NoMiddle G) (S : Stars G W) {x y u v : V}
    (ne : S.f x ≠ S.f y) (l : S.f x = S.f u) (r : S.f y = S.f v)
    (e : Retained S x y) (d : Retained S u v) : x = u ∧ y = v := by
  have c := h (fun z => S.f z = S.f x) (S.r (S.f x)) (S.r (S.f y)) x y u v
    (S.fixed _) (by rw [S.fixed]; exact ne.symm) rfl ne.symm l.symm
    (fun bad => ne (bad.symm.trans r.symm)) (S.close _) (S.close _)
    (l.symm ▸ S.close u) (r.symm ▸ S.close v) e.1 d.1
  rcases c with eq | ⟨rfl, a | a⟩ | ⟨rfl,a | a⟩
  · exact eq
  · refine ⟨rfl, ?_⟩
    by_contra diff
    apply d.2.2
    rw [Extra, ← r, ← a]
    exact ⟨Ne.symm diff,e.1.symm⟩
  · refine ⟨rfl, ?_⟩
    by_contra diff
    apply e.2.2
    rw [Extra, ← a]
    exact ⟨diff,d.1.symm⟩
  · refine ⟨?_,rfl⟩
    by_contra diff
    apply d.2.1
    rw [Extra, ← l, ← a]
    exact ⟨Ne.symm diff,e.1⟩
  refine ⟨?_,rfl⟩
  by_contra diff
  apply e.2.1
  rw [Extra, ← a]
  exact ⟨diff,d.1⟩

theorem triangle_star_count [Fintype V] [Fintype W] [DecidableRel G.Adj] [Nonempty V]
    (h : NoMiddle G) (S : Stars G W) [DecidableRel (quotientGraph G S.f).Adj] :
    G.edgeFinset.card + 2*Fintype.card W ≤
      (quotientGraph G S.f).edgeFinset.card + 2*Fintype.card V := by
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
  have counter : ∀ x, ∃ z : V, ∀ y, G.Adj x y → Extra S x y → y = z := by
    intro x
    by_cases ex : ∃ y, G.Adj x y ∧ Extra S x y
    · obtain ⟨z,xz,az⟩ := ex
      exact ⟨z,fun _ xy ay => one_third h ay.1.symm xy ay.2 xz az.2⟩
    exact ⟨x, fun y xy ay => (ex ⟨y,xy,ay⟩).elim⟩
  choose third third_eq using counter
  have rep : ∀ d : Q.Dart, ∃ p : V × V, ∀ x y, S.f x = d.fst → S.f y = d.snd →
      Retained S x y → p = (x,y) := by
    intro d
    by_cases ex : ∃ u v, S.f u = d.fst ∧ S.f v = d.snd ∧ Retained S u v
    · obtain ⟨u,v,a,b,e⟩ := ex
      refine ⟨(u,v), fun x y l r f => ?_⟩
      have w := single_cross h S (by rw [a,b]; exact d.adj.1)
        (a.trans l.symm) (b.trans r.symm) e f
      exact Prod.ext w.1 w.2
    exact ⟨Classical.arbitrary _, fun x y l r f => (ex ⟨x,y,l,r,f⟩).elim⟩
  choose pair pair_eq using rep
  let T := (↥rootᶜ × Bool × Bool) ⊕ Q.Dart
  let back : T → V × V
    | .inl (x,false,false) => (x.val,S.r (S.f x.val))
    | .inl (x,false,true) => (S.r (S.f x.val),x.val)
    | .inl (x,true,false) => (x.val,third x.val)
    | .inl (x,true,true) => (third x.val,x.val)
    | .inr d => pair d
  have encode : ∀ d : G.Dart, ∃ t : T, back t = d.toProd := by
    rintro ⟨⟨x,y⟩, e⟩
    change G.Adj x y at e
    by_cases a : Extra S x y
    · exact ⟨.inl (⟨x,leaf x a.1⟩,true,false),Prod.ext rfl (third_eq x y e a).symm⟩
    by_cases b : Extra S y x
    · exact ⟨.inl (⟨y,leaf y b.1⟩,true,true),Prod.ext (third_eq y x e.symm b).symm rfl⟩
    by_cases eq : S.f x = S.f y
    · by_cases hx : x = S.r (S.f x)
      · have t : S.r (S.f y) = x := by rw [← eq,← hx]
        exact ⟨.inl (⟨y,leaf y (fun f => e.ne' (f.trans t))⟩,false,true),Prod.ext t rfl⟩
      have t : S.r (S.f x) = y := by
        have cy := S.close y
        rw [← eq] at cy
        exact cy.resolve_right (fun f => a ⟨hx,f⟩)
      exact ⟨.inl (⟨x,leaf x hx⟩,false,false),Prod.ext rfl t⟩
    let d : Q.Dart := ⟨(S.f x,S.f y),eq,x,y,rfl,rfl,e⟩
    exact ⟨.inr d,pair_eq d x y rfl rfl ⟨e,a,b⟩⟩
  choose g hg using encode
  have inj : Function.Injective g :=
    fun a b e => SimpleGraph.Dart.ext a b ((hg a).symm.trans ((congrArg back e).trans (hg b)))
  have bound := Fintype.card_le_of_injective _ inj
  unfold T Q at bound
  rw [SimpleGraph.dart_card_eq_twice_card_edges, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,rootCard,
    SimpleGraph.dart_card_eq_twice_card_edges] at bound
  have le := Fintype.card_le_of_injective _ (Function.LeftInverse.injective S.fixed)
  omega


theorem mader_five [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (m : MaderSeven) (free : Excludes G 7) : G.edgeFinset.card + 5 ≤ 5 * Fintype.card V := by
  by_cases big : 7 ≤ Fintype.card V
  · have := m _ G free big
    omega
  have deg : ∀ x ∈ (Finset.univ : Finset V), G.degree x ≤ Fintype.card V - 1 := by
    intro x _
    have := G.degree_lt_card_verts x
    omega
  have bound := Finset.sum_le_card_nsmul Finset.univ (fun x => G.degree x) _ deg
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.card_univ, smul_eq_mul] at bound
  have pos := Fintype.card_pos (α := V)
  have t := Nat.mul_le_mul_right (Fintype.card V - 1) (show Fintype.card V ≤ 6 by omega)
  omega

theorem middle_density [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (m : MaderSeven) (free : Excludes G 7) (h : NoMiddle G)
    (floor : ∀ x, 6 ≤ (near G Finset.univ x).card) :
    16384*(G.edgeFinset.card+5) ≤ 51617*Fintype.card V := by
  classical
  obtain ⟨s,dom,small⟩ := small_sample floor
  obtain ⟨S⟩ := dom_stars dom
  let : Nonempty ↥s := Nonempty.map S.f inferInstance
  have cap := mader_five m (exclusion_mono free (star_minor S))
  have count := triangle_star_count h S
  rw [Fintype.card_coe] at count cap
  omega

/-- The seven-critical case of the Kostochka-Yancey lower bound. -/
def CriticalDensity : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V),
    CriticalOn G s 6 → 10*s.card ≤ 3*edgeCount G s + 7

theorem middle_six [Fintype V] (m : MaderSeven) (ky : CriticalDensity)
    (free : Excludes G 7) (h : NoMiddle G) : G.Colorable 6 := by
  classical
  apply paint_univ.mp
  by_contra fail
  obtain ⟨s,_,bad⟩ := minimal_obstruction fail
  let : Nonempty ↥s := (nonempty_critical (by decide) bad).to_subtype
  let H := G.induce (s : Set V)
  have floor : ∀ x : ↥s, 6 ≤ (near H Finset.univ x).card := by
    intro x
    have id : near H Finset.univ x = H.neighborFinset x := by
      ext y
      simp [near,SimpleGraph.mem_neighborFinset]
    rw [id,SimpleGraph.card_neighborFinset_eq_degree,degree_identity (G := G)]
    exact critical_seven bad x.property
  have cap := middle_density m (exclusion_mono free (induced_minor G s))
    (middle_induced h _) floor
  have cast : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
  rw [cast] at cap
  have density := ky V G s bad
  unfold edgeCount at density
  omega

/-- The weighted version uses expected counts scaled by 4^7 and by a
common denominator N. The combinatorial charging argument is separate. -/
theorem middle_budget {n e squares pentagons hexagons N centers loss : ℕ}
    (pos : 0 < N) (ky : 10*n ≤ 3*e + 7)
    (size : centers ≤ 6283*n*N)
    (charges : loss ≤ (11136*squares + 2160*pentagons + 972*hexagons)*N)
    (cap : 16384*(e+5)*N ≤ 32768*n*N + 3*centers + loss) :
    8989*n + 131072 ≤ 33408*squares + 6480*pentagons + 2916*hexagons := by
  have a := Nat.mul_le_mul_right N ky
  apply Nat.le_of_mul_le_mul_right _ pos
  simp only [Nat.add_mul, Nat.mul_assoc] at *
  omega

end HadwigerSevenColoringAndMinorSystems
