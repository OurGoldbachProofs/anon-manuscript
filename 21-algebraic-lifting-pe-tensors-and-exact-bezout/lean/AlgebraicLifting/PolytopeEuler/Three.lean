import AlgebraicLifting.PolytopeEuler.Vertices

/-! Euler's equation, incidence bounds and regular face degrees in dimension three. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s t a b : Finset E}

theorem euler_three (hs : s.Nonempty) (hd : dim s = 3) :
    (f s 0 : ℤ) - f s 1 + f s 2 = 2 := by
  have he := euler_by_rank hs
  rw [hd] at he
  norm_num [sum_range_succ] at he
  omega

theorem facet_above_vertex (hs : s.Nonempty) (hd : dim s = 3) (ht : t ∈ layer s 0) :
    (between s t 2).Nonempty := by
  obtain ⟨ht,h₀⟩ := mem_layer.mp ht
  obtain ⟨a,ha,hne⟩ := intervening hs ht (by omega)
  obtain ⟨ha,hsub⟩ := mem_cofaces.mp ha
  have h₁ := dim_strict hs ht (face_sub ha) hsub
  have h₂ := dim_lt hs ha hne
  by_cases e : dim a = 2
  · exact ⟨a,mem_between.mpr ⟨ha,e,hsub.1⟩⟩
  have hx := diamond hs ha (by omega)
  rw [show dim a + 1 = 2 by omega] at hx
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (between s a 2).card by omega)
  obtain ⟨hb,hb',h⟩ := mem_between.mp hb
  exact ⟨b,mem_between.mpr ⟨hb,hb',Subset.trans hsub.1 h⟩⟩

theorem unique_edge (hs : s.Nonempty) (ha : a ∈ layer s 2) (hb : b ∈ layer s 2)
    (he : a ≠ b) {e e' : Finset E}
    (h₁ : e ∈ layer s 1) (h₂ : e' ∈ layer s 1)
    (h₃ : e ⊆ a) (h₄ : e ⊆ b) (h₅ : e' ⊆ a) (h₆ : e' ⊆ b) : e = e' := by
  obtain ⟨ha,ha'⟩ := mem_layer.mp ha
  obtain ⟨hb,hb'⟩ := mem_layer.mp hb
  obtain ⟨h₁,h₁'⟩ := mem_layer.mp h₁
  obtain ⟨h₂,h₂'⟩ := mem_layer.mp h₂
  obtain ⟨x,hx⟩ := face_nonempty hs h₁
  have hf := face_inter ha hb (h₃ hx) (h₄ hx)
  have hlt : dim (a ∩ b) < 2 := by
    by_contra! h
    exact he ((face_eq hs hf ha inter_subset_left (by omega)).symm.trans
      (face_eq hs hf hb inter_subset_right (by omega)))
  exact (face_eq hs h₁ hf (subset_inter h₃ h₄) (by omega)).trans
    (face_eq hs h₂ hf (subset_inter h₅ h₆) (by omega)).symm

theorem vertex_min (hs : s.Nonempty) (hd : dim s = 3) (ht : t ∈ layer s 0) :
    3 ≤ (between s t 1).card := by
  obtain ⟨a,ha⟩ := facet_above_vertex hs hd ht
  obtain ⟨ha,ha',hta⟩ := mem_between.mp ha
  obtain ⟨ht,h₀⟩ := mem_layer.mp ht
  have hm (b) (hb : b ∈ faces s) (hb' : dim b = 2) (htb : t ⊆ b) :
      1 < (between b t 1).card := by
    have h := diamond (face_nonempty hs hb) ((face_interval hb).mpr ⟨ht,htb⟩) (by omega)
    norm_num [h₀] at h
    omega
  have lift {b e} (hb : b ∈ faces s) (he : e ∈ between b t 1) :
      e ∈ between s t 1 ∧ e ∈ layer s 1 ∧ e ⊆ b := by
    obtain ⟨he,h₁,hte⟩ := mem_between.mp he
    have h := ((face_interval hb).mp he).1
    exact ⟨mem_between.mpr ⟨h,h₁,hte⟩,mem_layer.mpr ⟨h,h₁⟩,face_sub he⟩
  obtain ⟨e,he,e',he',hne⟩ := one_lt_card.mp (hm _ ha ha' hta)
  obtain ⟨hle,h₁,hea⟩ := lift ha he
  obtain ⟨hle',h₁',hea'⟩ := lift ha he'
  have hf := diamond hs (mem_layer.mp h₁).1 (by have := (mem_layer.mp h₁).2; omega)
  norm_num [(mem_layer.mp h₁).2] at hf
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (show 1 < (between s e 2).card by omega) a
  obtain ⟨hb,hb',heb⟩ := mem_between.mp hb
  obtain ⟨e'',he'',hne'⟩ := exists_mem_ne
    (hm _ hb hb' (Subset.trans (mem_between.mp he).2.2 heb)) e
  obtain ⟨hle'',_,heb'⟩ := lift hb he''
  refine two_lt_card.mpr ⟨e,hle,e',hle',e'',hle'',hne,hne'.symm,fun h => hne ?_⟩
  exact unique_edge hs (mem_layer.mpr ⟨ha,ha'⟩) (mem_layer.mpr ⟨hb,hb'⟩)
    hba.symm h₁ h₁' hea heb hea' (h.symm ▸ heb')

omit [FiniteDimensional ℝ E] in
theorem incidence (s : Finset E) (i j : ℕ) :
    ∑ t ∈ layer s i, (between s t j).card = ∑ t ∈ layer s j, f t i := by
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := layer s i) (t := layer s j)
    (fun a b : Finset E => a ⊆ b)
  refine he.trans (sum_congr rfl fun t ht => ?_)
  have h : bipartiteBelow (fun a b : Finset E => a ⊆ b) (layer s i) t = layer t i := by
    ext a
    rw [mem_bipartiteBelow,mem_layer,mem_layer,face_interval (mem_layer.mp ht).1]
    exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm
  rw [h]
  rfl

theorem edge_vertex_flags (hs : s.Nonempty) :
    ∑ t ∈ layer s 0, (between s t 1).card = 2 * f s 1 := by
  rw [incidence,sum_congr rfl (show ∀ a ∈ layer s 1, f a 0 = 2 from fun a h =>
    edge_vertices (face_nonempty hs (mem_layer.mp h).1) (mem_layer.mp h).2),
    sum_const,smul_eq_mul,mul_comm]
  rfl

theorem edge_facet_flags (hs : s.Nonempty) (hd : dim s = 3) :
    ∑ t ∈ layer s 2, f t 1 = 2 * f s 1 := by
  have h (a) (ha : a ∈ layer s 1) : (between s a 2).card = 2 := by
    obtain ⟨h,h'⟩ := mem_layer.mp ha
    simpa only [h'] using diamond hs h (by omega)
  rw [← incidence,sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem three_bounds (hs : s.Nonempty) (hd : dim s = 3) (hr : Reduced s) :
    3 * f s 2 ≤ 2 * f s 1 ∧ 3 * f s 0 ≤ 2 * f s 1 ∧
    f s 2 + 4 ≤ 2 * f s 0 ∧ f s 0 + 4 ≤ 2 * f s 2 := by
  have hf : 3 * f s 2 ≤ 2 * f s 1 := by
    rw [← edge_facet_flags hs hd,mul_comm]
    exact card_nsmul_le_sum _ _ _ (fun _ h => polygon_min (face_nonempty hs (mem_layer.mp h).1)
      (hr.face (mem_layer.mp h).1) (mem_layer.mp h).2)
  have hv : 3 * f s 0 ≤ 2 * f s 1 := by
    rw [← edge_vertex_flags hs,mul_comm]
    exact card_nsmul_le_sum _ _ _ (fun _ => vertex_min hs hd)
  have he := euler_three hs hd
  omega

theorem regular_pairs (hs : s.Nonempty) (hd : dim s = 3) (hr : Reduced s)
    {p q : ℕ} (hp : ∀ a ∈ layer s 2, f a 1 = p) (hq : ∀ a ∈ layer s 0, (between s a 1).card = q) :
    (p,q) ∈ ({(3,3),(3,4),(3,5),(4,3),(5,3)} : Finset (ℕ × ℕ)) := by
  have hf : f s 2 * p = 2 * f s 1 := by
    have h := edge_facet_flags hs hd
    rw [sum_congr rfl hp,sum_const,smul_eq_mul] at h
    exact h
  have hv : f s 0 * q = 2 * f s 1 := by
    have h := edge_vertex_flags hs
    rw [sum_congr rfl hq,sum_const,smul_eq_mul] at h
    exact h
  obtain ⟨a,b,c,d⟩ := three_bounds hs hd hr
  have he := euler_three hs hd
  have h₁ : 3 ≤ p := le_of_mul_le_mul_left (show f s 2 * 3 ≤ f s 2 * p by omega)
    (show 0 < f s 2 by omega)
  have h₂ : 3 ≤ q := le_of_mul_le_mul_left (show f s 0 * 3 ≤ f s 0 * q by omega)
    (show 0 < f s 0 by omega)
  have h₃ : p < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left (f s 2) h
    omega
  have h₄ : q < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left (f s 0) h
    omega
  have h₅ : p < 4 ∨ q < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left (f s 2) h.1
    have := Nat.mul_le_mul_left (f s 0) h.2
    omega
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem euler_polytope {P : Set (Fin 3 → ℝ)}
    (hp : ∃ t : Finset (Fin 3 → ℝ), P = convexHull ℝ (t : Set (Fin 3 → ℝ)))
    (hi : (interior P).Nonempty) :
    ∃ s : Finset (Fin 3 → ℝ), (s : Set (Fin 3 → ℝ)) = P.extremePoints ℝ ∧
      P = convexHull ℝ (s : Set (Fin 3 → ℝ)) ∧
      (f s 0 : ℤ) - f s 1 + f s 2 = 2 ∧
      3 * f s 2 ≤ 2 * f s 1 ∧ 3 * f s 0 ≤ 2 * f s 1 ∧
      f s 2 + 4 ≤ 2 * f s 0 ∧ f s 0 + 4 ≤ 2 * f s 2 := by
  obtain ⟨s,he,hp,hr⟩ := vertices_exist hp
  rw [hp] at hi
  have hd : dim s = 3 := by rw [dim_full hi,finrank_pi,Fintype.card_fin]
  have hs := nonempty_of_full hi
  exact ⟨s,he,hp,euler_three hs hd,three_bounds hs hd hr⟩

end AlgebraicLifting.PolytopeEuler

