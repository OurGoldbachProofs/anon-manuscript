import AlgebraicLifting.PolytopeEuler.Dissection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Exposed faces of a finite point configuration, recorded by the complete
set of generators on their supporting hyperplane. No genericity is required. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def winners (s : Finset E) (u : Dual ℝ E) : Finset E :=
  s.filter fun x => ∀ y ∈ s, u y ≤ u x

def faces (s : Finset E) : Finset (Finset E) :=
  s.powerset.filter fun t => ∃ u : Dual ℝ E, winners s u = t

def dim (t : Finset E) : ℕ := finrank ℝ (vectorSpan ℝ (t : Set E))

def f (s : Finset E) (k : ℕ) : ℕ := ((faces s).filter fun t => dim t = k).card

variable {s t a : Finset E} {u : Dual ℝ E} {x y : E}

theorem mem_winners : x ∈ winners s u ↔ x ∈ s ∧ ∀ y ∈ s, u y ≤ u x := mem_filter

theorem winners_sub (s : Finset E) (u : Dual ℝ E) : winners s u ⊆ s :=
  filter_subset _ _

theorem winners_nonempty (hs : s.Nonempty) (u : Dual ℝ E) : (winners s u).Nonempty := by
  obtain ⟨x,hx,he⟩ := exists_max_image s u hs
  exact ⟨x,mem_winners.mpr ⟨hx,he⟩⟩

theorem winners_eq (hx : x ∈ winners s u) (hy : y ∈ winners s u) : u x = u y :=
  le_antisymm ((mem_winners.mp hy).2 x (winners_sub _ _ hx))
    ((mem_winners.mp hx).2 y (winners_sub _ _ hy))

theorem winners_lt (hx : x ∈ winners s u) (hy : y ∈ s) (hny : y ∉ winners s u) :
    u y < u x := by
  refine lt_of_le_of_ne ((mem_winners.mp hx).2 y hy) fun e => hny ?_
  exact mem_winners.mpr ⟨hy,fun z hz => ((mem_winners.mp hx).2 z hz).trans_eq e.symm⟩

theorem mem_faces : t ∈ faces s ↔ ∃ u : Dual ℝ E, winners s u = t := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨u,rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (winners_sub _ _),u,rfl⟩

theorem self_face (s : Finset E) : s ∈ faces s := by
  refine mem_faces.mpr ⟨0,?_⟩
  exact filter_true_of_mem fun x _ y _ => le_rfl

theorem face_sub (ht : t ∈ faces s) : t ⊆ s := mem_powerset.mp (mem_filter.mp ht).1

theorem face_nonempty (hs : s.Nonempty) (ht : t ∈ faces s) : t.Nonempty := by
  obtain ⟨u,rfl⟩ := mem_faces.mp ht
  exact winners_nonempty hs u

theorem winners_iff (ht : t ⊆ s) (hx : x ∈ t) :
    winners s u = t ↔ (∀ y ∈ t, u y = u x) ∧ ∀ y ∈ s \ t, u y < u x := by
  constructor
  · rintro rfl
    exact ⟨fun _ h => winners_eq h hx,fun _ h => winners_lt hx (mem_sdiff.mp h).1 (mem_sdiff.mp h).2⟩
  rintro ⟨he,hl⟩
  ext y
  constructor
  · intro h
    by_contra hy
    exact (hl y (mem_sdiff.mpr ⟨winners_sub _ _ h,hy⟩)).not_ge ((mem_winners.mp h).2 _ (ht hx))
  intro hy
  refine mem_winners.mpr ⟨ht hy,fun z hz => ?_⟩
  rw [he y hy]
  by_cases h : z ∈ t
  · exact (he z h).le
  exact (hl _ (mem_sdiff.mpr ⟨hz,h⟩)).le

def flat (t : Finset E) := (vectorSpan ℝ (t : Set E)).dualAnnihilator

theorem mem_flat (hx : x ∈ t) : u ∈ flat t ↔ ∀ y ∈ t, u y = u x := by
  rw [flat,Submodule.mem_dualAnnihilator]
  constructor
  · intro h y hy
    have he : u (y-x) = 0 := h _ (vsub_mem_vectorSpan ℝ (s := (t : Set E)) hy hx)
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  intro h
  suffices H : vectorSpan ℝ (t : Set E) ≤ LinearMap.ker u from fun _ hw => H hw
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_vsub.mp hz
  change u (a-b) = 0
  rw [map_sub,h a ha,h b hb,sub_self]

theorem winners_flat (hs : s.Nonempty) (u : Dual ℝ E) : u ∈ flat (winners s u) := by
  obtain ⟨x,hx⟩ := winners_nonempty hs u
  exact (mem_flat hx).mpr fun _ hy => winners_eq hy hx

variable [FiniteDimensional ℝ E]

theorem rank_flat (s : Finset E) : dim s + finrank ℝ (flat s) = finrank ℝ E :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq _

theorem dim_le (s : Finset E) : dim s ≤ finrank ℝ E := Nat.le.intro (rank_flat s)

theorem dim_strict (hs : s.Nonempty) (ht : t ∈ faces s) (ha : a ⊆ s) (h : t ⊂ a) : dim t < dim a := by
  obtain ⟨u,rfl⟩ := mem_faces.mp ht
  obtain ⟨y,hy,hn⟩ := not_subset.mp h.2
  obtain ⟨x,hx⟩ := winners_nonempty hs u
  have hm := vectorSpan_mono ℝ (show (winners s u : Set E) ⊆ (a : Set E) from h.1)
  by_contra! hn'
  have he := Submodule.eq_of_le_of_finrank_le hm hn'
  have hu : u ∈ flat a := by rw [flat,← he]; exact winners_flat hs u
  exact hn (mem_winners.mpr ⟨ha hy,fun z hz => ((mem_winners.mp hx).2 z hz).trans_eq
    ((mem_flat (h.1 hx)).mp hu _ hy).symm⟩)

def sector (s t : Finset E) := {u : Dual ℝ E | winners s u = t}

omit [FiniteDimensional ℝ E] in
theorem sector_cell (hs : s.Nonempty) (ht : t ∈ faces s) : Cell (sector s t) (flat t) := by
  obtain ⟨x,hx⟩ := face_nonempty hs ht
  let L (y : E) : Dual ℝ (Dual ℝ E) := LinearMap.applyₗ y - LinearMap.applyₗ x
  have he : sector s t = (flat t : Set (Dual ℝ E)) ∩
      ⋂ y : ↥(s \ t), {u | L y u < 0} := by
    ext u
    simp only [sector,Set.mem_ofPred_eq,Set.mem_inter_iff,SetLike.mem_coe,Set.mem_iInter,
      mem_flat hx,winners_iff (face_sub ht) hx,Subtype.forall,L,LinearMap.sub_apply,
      sub_neg]
    rfl
  rw [he]
  exact (Cell.whole _).slice (fun y : ↥(s \ t) => L y)

theorem euler_weight (hs : s.Nonempty) :
    ∑ t ∈ faces s, weight (sector s t) = (-1 : ℤ) ^ finrank ℝ E := by
  let L : Finset (Dual ℝ (Dual ℝ E)) := (s ×ˢ s).image fun p =>
    LinearMap.applyₗ p.1 - LinearMap.applyₗ p.2
  have h : Cell Set.univ (⊤ : Submodule ℝ (Dual ℝ E)) := Cell.whole ⊤
  have he := dissection (faces s) (sector s) (fun _ ht => ⟨_,sector_cell hs ht⟩) h
    (fun u _ => ⟨winners s u,⟨mem_faces.mpr ⟨u,rfl⟩,rfl⟩,fun _ hm => Eq.symm hm.2⟩) L
  have hs' : ∀ u ∈ (Set.univ : Set (Dual ℝ E)), ∀ v ∈ (Set.univ : Set (Dual ℝ E)),
      (∀ g ∈ L, g u ≤ 0 ↔ g v ≤ 0) → ∀ t ∈ faces s, u ∈ sector s t → v ∈ sector s t := by
    intro u _ v _ hg t _ ht
    change winners s u = t at ht
    change winners s v = t
    rw [← ht]
    ext x
    simp only [mem_winners]
    refine and_congr_right fun hx => forall_congr' fun y => forall_congr' fun hy => ?_
    have hu := hg _ (mem_image_of_mem (fun p : E × E => LinearMap.applyₗ (R := ℝ) p.1 -
      LinearMap.applyₗ p.2) (show (y,x) ∈ s ×ˢ s from mem_product.mpr ⟨hy,hx⟩))
    exact (sub_nonpos.symm.trans (hu.trans sub_nonpos)).symm
  simpa only [h.weight_eq Set.univ_nonempty,finrank_top,Subspace.dual_finrank_eq,Set.univ_inter]
    using (he hs').symm

theorem euler_all (hs : s.Nonempty) :
    ∑ t ∈ faces s, (-1 : ℤ) ^ dim t = 1 := by
  have he : ∀ t ∈ faces s, (-1 : ℤ) ^ dim t =
      (-1 : ℤ) ^ finrank ℝ E * weight (sector s t) := by
    intro t ht
    rw [(sector_cell hs ht).weight_eq (mem_faces.mp ht),← rank_flat t,pow_add,
      mul_assoc,← pow_add,← two_mul,pow_mul]
    norm_num
  rw [sum_congr rfl he,← mul_sum,euler_weight hs,← pow_add,← two_mul,pow_mul]
  norm_num

theorem euler_poincare (hs : s.Nonempty) :
    ∑ t ∈ (faces s).erase s, (-1 : ℤ) ^ dim t = 1 - (-1 : ℤ) ^ dim s := by
  rw [sum_erase_eq_sub (self_face s),euler_all hs]

end AlgebraicLifting.PolytopeEuler

