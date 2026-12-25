import TwistCompatibility.Elliptic.Boundary.Parameters

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

theorem triple_bound {x y : ℕ} (hx : x < 256) (hy : y < 256) :
    ∀ t ∈ triple x y, t < 256 := by
  intro t ht
  simp [triple] at ht
  rcases ht with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact Nat.xor_lt_two_pow (n := 8) hx hy

theorem adjust_regular {x y : ℕ} (hx : x < 256) (hy : y < 256)
    (ho : planeOutputs (triple x y) = true) (a b : ℕ)
    (ha : a ∈ [0,1]) (hb : b ∈ [0,1]) :
    ((planePorts x y).adjusted a b).regular := by
  simp only [planeOutputs,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.or_eq_true,bne_iff_ne] at ho
  obtain ⟨⟨hi,hf⟩,hs⟩ := ho.2 a ha b hb
  have ht (t : ℕ) (h : t ∈ triple x y) := triple_bound hx hy _ h
  have hz {r : ℕ} (hr : r < 4) (he : read₂ r = 0) : r = 0 :=
    read_inj hr (by decide) (he.trans read_zero.symm)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro p hE hF
    by_contra hp
    obtain ⟨t,hm,hr⟩ := code_of_parameter x y _ hp
    obtain ⟨he',hf'⟩ := adjusted_read hr a b ha hb
    exact (hi t hm).elim (fun ne => ne (hz (e_small _ (ht t hm)) (he'.symm.trans hE)))
      (fun ne => ne (hz (f_small _ _ _ (ht t hm) ha hb) (hf'.symm.trans hF)))
  · intro he
    obtain ⟨t,hm,hne⟩ := ho.1
    obtain ⟨p,_,hr⟩ := parameter_of_code x y _ hm
    have hp := (adjusted_read hr a b ha hb).1
    rw [he, LinearMap.zero_apply] at hp
    exact hne (hz (e_small _ (ht t hm)) hp.symm)
  · intro he
    obtain ⟨t,hm,hne⟩ := hf
    obtain ⟨p,_,hr⟩ := parameter_of_code x y _ hm
    have hp := (adjusted_read hr a b ha hb).2
    rw [he, LinearMap.zero_apply] at hp
    exact hne (hz (f_small _ _ _ (ht t hm) ha hb) hp.symm)
  · intro he
    obtain ⟨t,hm,hne⟩ := hs
    obtain ⟨p,_,hr⟩ := parameter_of_code x y _ hm
    obtain ⟨he',hf'⟩ := adjusted_read hr a b ha hb
    have hp := LinearMap.congr_fun he p
    rw [LinearMap.add_apply,LinearMap.zero_apply,he',hf'] at hp
    apply hne
    apply read_inj (e_small _ (ht t hm)) (f_small _ _ _ (ht t hm) ha hb)
    ext i
    exact CharTwo.add_eq_zero.mp (congrFun hp i)

theorem scalar_index (c : F) : ∃ a ∈ ([0,1] : List ℕ), (a : F) = c := by
  revert c
  decide +kernel

theorem eligible_ports (x y : ℕ) (hx : x < 256) (hy : y < 256)
    (ho : eligible (triple x y) = true) :
    (planePorts x y).Isotropic ∧ (∀ a b, ((planePorts x y).adjusted a b).regular) := by
  have hi : ox x y = false := by
    have h := ho
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h
    exact h.1.1 x (by simp [triple]) y (by simp [triple])
  have hw : planeOutputs (triple x y) = true := by
    simp only [eligible,Bool.and_eq_true] at ho
    simp only [planeOutputs,Bool.and_eq_true]
    exact ⟨ho.1.2,ho.2⟩
  refine ⟨ports_isotropic hi,?_⟩
  intro a b
  obtain ⟨a',ha,rfl⟩ := scalar_index a
  obtain ⟨b',hb,rfl⟩ := scalar_index b
  exact adjust_regular hx hy hw _ _ ha hb

theorem plane_valid (s : Codes) (hs : s ∈ planes) :
    ∃ x < 256, ∃ y < 256, s = triple x y ∧ planeOK x y = true ∧ eligible s = true := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hs
  obtain ⟨y,hm,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hy,hok⟩ := List.mem_filter.mp hm
  refine ⟨x,List.mem_range.mp hx,y,List.mem_range.mp hy,rfl,hok,?_⟩
  simp only [planeOK,Bool.and_eq_true,Bool.not_eq_true'] at hok
  have ho := triple_orthogonal hok.1.2
  have hh := hok.2
  simp only [eligible,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
  simp only [planeOutputs,Bool.and_eq_true,List.all_eq_true] at hh
  refine ⟨⟨?_,hh.1⟩,hh.2⟩
  intro u hu v hv
  have hv' := ho u hu v hv
  rw [ox_eq] at hv'
  cases hc : ox u v
  · rfl
  · rw [hc] at hv'
    exact (one_ne_zero hv').elim

/-- Every two-plane test gives the exact boundary ports and satisfies
all four output conditions. Each listed nonzero code is attained. -/
theorem represent (s : Codes) (hs : s ∈ planes) :
    ∃ P : Ports F 2, P.Isotropic ∧ (∀ a b, (P.adjusted a b).regular) ∧
      ∀ x ∈ s, ∃ p, p ≠ 0 ∧ P.E p = colE x ∧ P.F p = colF x ∧ P.h p = colH x ∧ P.c p = colC x := by
  obtain ⟨x,hx,y,hy,rfl,_,ho⟩ := plane_valid s hs
  obtain ⟨hi,hr⟩ := eligible_ports x y hx hy ho
  exact ⟨planePorts x y,hi,hr,parameter_of_code x y⟩

end TwistCompatibility.Elliptic.Boundary
