module

public import HadwigerSevenColoringAndMinorSystems.HscReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

theorem star_connected {W : Type} (f : V → W) (r : W → V) (section_eq : ∀ i, f (r i) = i)
    (spokes : ∀ x, x = r (f x) ∨ G.Adj (r (f x)) x) :
    ∀ i, Linked G.Adj {x | f x = i} := by
  intro i P step x hx y hy px
  have center : r i ∈ {z | f z = i} := section_eq i
  have reach : P (r i) := by
    have b := spokes x
    rw [show f x = i from hx] at b
    exact b.elim (fun e => e ▸ px) (fun e => step x hx _ center e.symm px)
  have b := spokes y
  rw [show f y = i from hy] at b
  exact b.elim (fun e => e.symm ▸ reach) (fun e => step _ center y hy e reach)

theorem spare (s : Finset (Fin k)) (h : s.card < k) : ∃ a, a ∉ s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin k)).card by simpa using h)
  exact ⟨a, ha⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {u v : V}

def rim (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :=
  (near G Finset.univ u).erase v

theorem rim_mem {x : V} : x ∈ rim G u v ↔ x ≠ v ∧ G.Adj u x := by
  simp only [rim, Finset.mem_erase, near_mem, Finset.mem_univ, true_and]

theorem pair_extension (c : V → Fin k)
    (p : ∀ x, x ≠ u → x ≠ v → ∀ y, y ≠ u → y ≠ v → G.Adj x y → c x ≠ c y)
    (first : ((rim G u v).image c).card < k)
    (second : ((rim G v u).image c).card + 1 < k) : G.Colorable k := by
  obtain ⟨a, ha⟩ := spare _ first
  have small := lt_of_le_of_lt (Finset.card_insert_le a _) second
  obtain ⟨b, hb⟩ := spare _ small
  let f := fun x => if x = u then a else if x = v then b else c x
  have diff : a ≠ b := fun e => hb (Finset.mem_insert.mpr (.inl e.symm))
  have au : ∀ y, y ≠ v → G.Adj u y → a ≠ c y := by
    intro y ne e eq
    exact ha (Finset.mem_image.mpr ⟨y, rim_mem.mpr ⟨ne, e⟩, eq.symm⟩)
  have bv : ∀ y, y ≠ u → G.Adj v y → b ≠ c y := by
    intro y ne e eq
    exact hb (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, rim_mem.mpr ⟨ne,e⟩, eq.symm⟩))
  have left : ∀ x y, G.Adj x y → x = u → f x ≠ f y := by
    rintro _ y e rfl
    by_cases yp : y = v
    · subst y
      simpa only [f, e.ne', ↓reduceIte] using diff
    simpa only [f, e.ne', yp, ↓reduceIte] using au y yp e
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y e
  by_cases xu : x = u
  · exact left x y e xu
  by_cases yu : y = u
  · exact (left y x e.symm yu).symm
  by_cases xv : x = v
  · subst x
    simpa only [f, xu, yu, e.ne', ↓reduceIte] using bv y yu e
  by_cases yv : y = v
  · subst y
    simpa only [f, xu, yu, xv, ↓reduceIte] using (bv x xu e.symm).symm
  simpa only [f, xu, xv, yu, yv, ↓reduceIte] using p x xu xv y yu yv e

theorem double_star_trace (h : MinorCritical G k) (uv : G.Adj u v)
    {X Y : Finset V} (ne : X.Nonempty) (xu : X ⊆ rim G u v) (yv : Y ⊆ rim G v u)
    (dis : Disjoint X Y) (sx : Stable G X) (sy : Stable G Y) :
    ∃ c : V → Fin k,
      (∀ x, x ≠ u → x ≠ v → ∀ y, y ≠ u → y ≠ v → G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ X, c x = c u) ∧ (∀ y ∈ Y, c y = c v) := by
  let W := {z : V // z ∉ X ∪ Y}
  have hu : u ∉ X ∪ Y := by
    intro he
    rcases Finset.mem_union.mp he with hx | hy
    · exact (rim_mem.mp (xu hx)).2.ne rfl
    exact (rim_mem.mp (yv hy)).1 rfl
  have hv : v ∉ X ∪ Y := by
    intro he
    rcases Finset.mem_union.mp he with hx | hy
    · exact (rim_mem.mp (xu hx)).1 rfl
    exact (rim_mem.mp (yv hy)).2.ne rfl
  let a : W := ⟨u, hu⟩
  let b : W := ⟨v, hv⟩
  let f : V → W := fun x => if h : x ∈ X ∪ Y then (if x ∈ X then a else b) else ⟨x, h⟩
  have fx : ∀ x ∈ X, f x = a := by
    intro x hx
    simp [f, hx]
  have fy : ∀ y ∈ Y, f y = b := by
    intro y hy
    simp [f, hy, Finset.disjoint_left.mp dis.symm hy]
  have outside : ∀ x, x ∉ X ∪ Y → (f x).val = x := by
    intro x hx
    simp only [f, dite_eq_right hx]
  have sec : ∀ i : W, f i.val = i := fun i => Subtype.ext (outside _ i.property)
  have spokes : ∀ x, x = (f x).val ∨ G.Adj (f x).val x := by
    intro x
    by_cases x0 : x ∈ X ∪ Y
    · right
      rcases Finset.mem_union.mp x0 with hx | hy
      · rw [fx x hx]
        exact (rim_mem.mp (xu hx)).2
      rw [fy x hy]
      exact (rim_mem.mp (yv hy)).2
    exact .inl (outside x x0).symm
  obtain ⟨z, hz⟩ := ne
  have lt : Fintype.card W < Fintype.card V :=
    Fintype.card_subtype_lt (x := z) (fun e => e (Finset.mem_union.mpr (.inl hz)))
  obtain ⟨c⟩ := h.2 _ _ (contraction_minor f (fun i => ⟨i.val, sec i⟩)
    (star_connected f Subtype.val sec spokes)) lt
  refine ⟨fun x => c (f x), ?_, fun x hx => congrArg c ((fx x hx).trans (sec a).symm),
    fun y hy => congrArg c ((fy y hy).trans (sec b).symm)⟩
  intro x xn xm y yn ym e
  have xroot : f x = a → x ∈ X := by
    intro eq
    by_contra no
    by_cases mem : x ∈ Y
    · exact uv.ne (congrArg Subtype.val (eq.symm.trans (fy x mem)))
    exact xn ((outside x (by simp [no, mem])).symm.trans (congrArg Subtype.val eq))
  have yroot : f y = b → y ∈ Y := by
    intro eq
    by_contra no
    by_cases mem : y ∈ X
    · exact uv.ne (congrArg Subtype.val ((fx y mem).symm.trans eq))
    exact ym ((outside y (by simp [no, mem])).symm.trans (congrArg Subtype.val eq))
  have neq : f x ≠ f y := by
    intro eq
    by_cases hx : x ∈ Y
    · exact sy x hx y (yroot (eq.symm.trans (fy x hx))) e
    by_cases hy : y ∈ X
    · exact sx x (xroot (eq.trans (fx y hy))) y hy e
    by_cases hx' : x ∈ X
    · by_cases hy' : y ∈ Y
      · exact uv.ne (congrArg Subtype.val (((fx x hx').symm.trans eq).trans (fy y hy')))
      exact yn ((outside y (by simp [hy, hy'])).symm.trans
        (congrArg Subtype.val (eq.symm.trans (fx x hx'))))
    by_cases hy' : y ∈ Y
    · exact xm ((outside x (by simp [hx', hx])).symm.trans
        (congrArg Subtype.val (eq.trans (fy y hy'))))
    exact e.ne ((outside x (by simp [hx', hx])).symm.trans
      ((congrArg Subtype.val eq).trans (outside y (by simp [hy, hy']))))
  exact c.valid ⟨neq, x, y, rfl, rfl, e⟩


theorem double_star_obstruction (h : MinorCritical G k) (uv : G.Adj u v)
    {X Y : Finset V} (ne : X.Nonempty) (xu : X ⊆ rim G u v) (xv : X ⊆ rim G v u)
    (yv : Y ⊆ rim G v u) (dis : Disjoint X Y) (sx : Stable G X) (sy : Stable G Y)
    (su : (rim G u v).card + 1 < k + X.card)
    (sv : (rim G v u).card + 3 < k + X.card + Y.card) : False := by
  obtain ⟨c, hc, mx, my⟩ := double_star_trace h uv ne xu yv dis sx sy
  apply h.1
  apply pair_extension c hc
  · have := mono_charge xu c (c u) mx
    omega
  have sub : Y ⊆ rim G v u \ X :=
    fun _ hy => Finset.mem_sdiff.mpr ⟨yv hy, Finset.disjoint_left.mp dis.symm hy⟩
  have m' := mono_charge sub c (c v) my
  have cover : (rim G v u).image c ⊆ insert (c u) (((rim G v u) \ X).image c) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    by_cases hz' : z ∈ X
    · exact Finset.mem_insert.mpr (.inl (mx z hz'))
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz,hz'⟩,rfl⟩)
  have l := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have := Finset.card_sdiff_add_card_eq_card xv
  omega

/-- No four-clique in the neighborhood, equivalently the vertex is in no five-clique. -/
def OutsideFive (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop :=
  ∀ s ⊆ near G Finset.univ u, CompleteOn G s → s.card ≤ 3

omit [Fintype V] [DecidableRel G.Adj] in
theorem nonedge_pair {s : Finset V} (h : ¬ CompleteOn G s) :
    ∃ X ⊆ s, X.card = 2 ∧ Stable G X := by
  unfold CompleteOn at h
  push Not at h
  obtain ⟨a, ha, b, hb, ne, miss⟩ := h
  refine ⟨{a,b}, ?_, Finset.card_pair ne, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  intro x hx y hy e
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact e.ne rfl
  · exact miss e
  · exact miss e.symm
  exact e.ne rfl

theorem rim_size (uv : G.Adj u v) :
    (rim G u v).card + 1 = (near G Finset.univ u).card :=
  Finset.card_erase_add_one (near_mem.mpr ⟨Finset.mem_univ _, uv⟩)

theorem common_pair (h : MinorCritical G 6) (uv : G.Adj u v)
    (du : (near G Finset.univ u).card = 7) (free : OutsideFive G u) :
    ∃ X ⊆ rim G u v ∩ rim G v u, X.card = 2 ∧ Stable G X := by
  let S := rim G u v \ rim G v u
  have sub : S ⊆ near G Finset.univ u :=
    fun _ hx => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
  have clique : CompleteOn G S := by
    by_contra bad
    obtain ⟨X, small, size, st⟩ := nonedge_pair bad
    have forbid : ∀ x ∈ X, ¬G.Adj v x := by
      intro x hx e
      have w := Finset.mem_sdiff.mp (small hx)
      exact w.2 (rim_mem.mpr ⟨(rim_mem.mp w.1).2.ne', e⟩)
    have vi : v ∉ X := fun hv => (rim_mem.mp (Finset.mem_sdiff.mp (small hv)).1).1 rfl
    have ext : insert v X ⊆ near G Finset.univ u :=
      Finset.insert_subset (near_mem.mpr ⟨Finset.mem_univ _, uv⟩) (Finset.Subset.trans small sub)
    have ind : Stable G (insert v X) := by
      intro a ha b hb e
      rcases Finset.mem_insert.mp ha with rfl | ha₁ <;> rcases Finset.mem_insert.mp hb with rfl | hb₁
      · exact e.ne rfl
      · exact forbid _ hb₁ e
      · exact forbid _ ha₁ e.symm
      exact st a ha₁ b hb₁ e
    have t := dirac_saving h (Finset.insert_nonempty _ _) ext ind
    rw [Finset.card_insert_of_notMem vi, size, du] at t
    omega
  have s3 := free S sub clique
  have c3 : 3 ≤ (rim G u v ∩ rim G v u).card := by
    unfold S at s3
    rw [Finset.card_sdiff] at s3
    have r := rim_size uv
    rw [Finset.inter_comm] at s3
    omega
  apply nonedge_pair
  intro comp
  let C := rim G u v ∩ rim G v u
  have notin : v ∉ C := fun z => (rim_mem.mp (Finset.mem_inter.mp z).1).1 rfl
  have all : insert v C ⊆ near G Finset.univ u :=
    Finset.insert_subset (near_mem.mpr ⟨Finset.mem_univ _, uv⟩)
      (fun _ hx => (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).2)
  have cl : CompleteOn G (insert v C) := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl | ha₁ <;> rcases Finset.mem_insert.mp hb with rfl | hb₁
    · exact (ne rfl).elim
    · exact (rim_mem.mp (Finset.mem_inter.mp hb₁).2).2
    · exact (rim_mem.mp (Finset.mem_inter.mp ha₁).2).2.symm
    exact comp _ ha₁ _ hb₁ ne
  have l := free _ all cl
  rw [Finset.card_insert_of_notMem notin] at l
  unfold C at l
  omega

theorem seven_outside_independent (h : MinorCritical G 6)
    (du : (near G Finset.univ u).card = 7) (dv : (near G Finset.univ v).card = 7)
    (fu : OutsideFive G u) (fv : OutsideFive G v) : ¬G.Adj u v := by
  intro uv
  obtain ⟨X, sub, size, st⟩ := common_pair h uv du fu
  have xu : X ⊆ rim G u v := Finset.Subset.trans sub Finset.inter_subset_left
  have xv : X ⊆ rim G v u := Finset.Subset.trans sub Finset.inter_subset_right
  have ru := rim_size uv
  have rv := rim_size uv.symm
  have big : (rim G v u \ X).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card xv
    omega
  have missing : ¬CompleteOn G (rim G v u \ X) := by
    intro comp
    have l := fv (rim G v u \ X) (fun _ hx => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2) comp
    omega
  obtain ⟨Y, ys, sy, yt⟩ := nonedge_pair missing
  have dis : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp (ys hy)).2 hx
  exact double_star_obstruction h uv (Finset.card_pos.mp (by omega)) xu xv
    (fun _ hy => (Finset.mem_sdiff.mp (ys hy)).1) dis st yt (by omega) (by omega)

end HadwigerSevenColoringAndMinorSystems
