module

public import HadwigerSevenColoringAndMinorSystems.HscWidth
public import HadwigerSevenColoringAndMinorSystems.HscOdd
public import HadwigerSevenColoringAndMinorSystems.HscLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

theorem critical_minor [Fintype V] (h : ¬G.Colorable k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), IsMinor H G ∧ MinorCritical H k := by
  classical
  let P := fun n : ℕ => ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    Fintype.card W = n ∧ IsMinor H G ∧ ¬H.Colorable k
  have ne : ∃ n, P n := ⟨_, V, inferInstance, G, rfl, minor_refl _, h⟩
  obtain ⟨W, fi, H, eq, minor, bad⟩ := Nat.find_spec ne
  refine ⟨W, fi, H, minor, bad, ?_⟩
  intro X inst J sub less
  by_contra no
  have b := Nat.find_min' ne (m := Fintype.card X) ⟨X, inst, J, rfl, minor_trans sub minor, no⟩
  omega

theorem critical_exact [Fintype V] (h : MinorCritical G k) (pos : 0 < k) :
    G.Colorable (k+1) := by
  classical
  have hc := vertex_of_minor h pos
  obtain ⟨v,hv⟩ := nonempty_critical pos hc
  obtain ⟨c,pc⟩ := hc.2 _ (Finset.erase_ssubset hv)
  let f := fun x => if x = v then Fin.last k else (c x).castSucc
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y e
  by_cases a : x = v
  · subst x
    simpa only [f,e.ne',↓reduceIte] using (Fin.castSucc_ne_last (c y)).symm
  by_cases b : y = v
  · subst y
    simpa only [f,a,↓reduceIte] using Fin.castSucc_ne_last (c x)
  have d := pc x (Finset.mem_erase.mpr ⟨a, Finset.mem_univ _⟩)
    y (Finset.mem_erase.mpr ⟨b, Finset.mem_univ _⟩) e
  simp only [f,a,b,↓reduceIte]
  exact fun eq => d (Fin.ext (congrArg (@Fin.val (k+1)) eq))

def LowOutside [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  (near G Finset.univ x).card = 7 ∧ OutsideFive G x

theorem critical_low_stable [Fintype V] [DecidableRel G.Adj] (h : MinorCritical G 6)
    (U : Finset V) (lo : ∀ x ∈ U, LowOutside G x) : Stable G U := by
  classical
  intro x hx y hy
  exact seven_outside_independent h (lo x hx).1 (lo y hy).1 (lo x hx).2 (lo y hy).2

theorem degree_load [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (U : Finset V) :
    ∑ x, (near G Finset.univ x ∩ U).card = ∑ y ∈ U, (near G Finset.univ y).card := by
  classical
  have col : ∀ x, near G Finset.univ x ∩ U = U.filter (G.Adj x) := by
    intro x
    ext y
    simp [near_mem, and_comm]
  simp only [col]
  simp only [near, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

theorem outside_capacity [Fintype V] [DecidableRel G.Adj] (m : MaderSeven) (free : Excludes G 7)
    (h : MinorCritical G 6) (U : Finset V) (lo : ∀ x ∈ U, LowOutside G x) :
    9 * U.card + 30 ≤ 5 * Fintype.card V := by
  classical
  have st := critical_low_stable h U lo
  let D := fun x => near G Finset.univ x
  have points : ∀ x ∈ Finset.univ,
      (D x ∩ U).card + 5 + (if x ∈ U then 1 else 0)*2 ≤ (D x).card := by
    intro x _
    have md : 7 ≤ (D x).card := minimum_seven h free x
    by_cases hx : x ∈ U
    · have empty : D x ∩ U = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨dy,uy⟩ := Finset.mem_inter.mp hy
        exact st _ hx _ uy (near_mem.mp dy).2
      rw [empty, Finset.card_empty, ite_eq_left hx]
      omega
    rw [ite_eq_right hx]
    by_cases nz : (D x ∩ U).Nonempty
    · have a := dirac_saving h nz (v := x) Finset.inter_subset_left
        (fun _ ha _ hb => st _ (Finset.mem_inter.mp ha).2 _ (Finset.mem_inter.mp hb).2)
      change 6 + (D x ∩ U).card ≤ (D x).card + 1 at a
      omega
    have z := Finset.not_nonempty_iff_eq_empty.mp nz
    rw [z,Finset.card_empty]
    omega
  have tot := Finset.sum_le_sum points
  have hits : ∑ x, (D x ∩ U).card = U.card * 7 := by
    rw [degree_load (G := G) U, Finset.sum_congr rfl (fun x hx => (lo x hx).1),
      Finset.sum_const, smul_eq_mul]
  have count : ∑ x, (D x).card = 2 * G.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl
    intro x _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have eq : D x = G.neighborFinset x := by
      ext y
      simp [D,near_mem,SimpleGraph.mem_neighborFinset]
    rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hits, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Finset.sum_mul, ← Finset.card_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, count] at tot
  obtain ⟨v,_⟩ := nonempty_critical (by decide) (vertex_of_minor h (by decide))
  have seven := (minimum_seven h free v).trans (Finset.card_le_univ _)
  have upper := m _ G free seven
  omega

/-- Test only minors of minimum degree at least seven. -/
def LocalTest (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    IsMinor H G → (∀ x, 7 ≤ (near H Finset.univ x).card) → Nonempty W →
    (∃ x y, H.Adj x y ∧ LowOutside H x ∧ LowOutside H y) ∨
    (∃ U : Finset W, (∀ x ∈ U, LowOutside H x) ∧ 5*Fintype.card W < 9*U.card+30)

theorem local_test_six [Fintype V] (m : MaderSeven) (free : Excludes G 7)
    (test : LocalTest G) : G.Colorable 6 := by
  classical
  by_contra bad
  obtain ⟨W, fi, H, sub, h⟩ := critical_minor bad
  have no := exclusion_mono free sub
  obtain ⟨v,_⟩ := nonempty_critical (by decide) (vertex_of_minor h (by decide))
  rcases test W H sub (minimum_seven h no) ⟨v⟩ with ⟨x,y,e,a,b⟩ | ⟨U,lo,over⟩
  · exact seven_outside_independent h a.1 b.1 a.2 b.2 e
  exact Nat.not_le_of_lt over (outside_capacity m no h U lo)

end HadwigerSevenColoringAndMinorSystems
