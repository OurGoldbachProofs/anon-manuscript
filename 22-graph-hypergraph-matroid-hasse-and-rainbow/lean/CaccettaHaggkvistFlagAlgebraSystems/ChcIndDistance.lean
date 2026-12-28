import CaccettaHaggkvistFlagAlgebraSystems.ChcIndReach

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} {A : V → V → Prop} {S : Finset V} {x y : V} {a r m : ℕ}

/-- Two even positions near the start of a shortest path cannot be joined.
A forward arc shortens the path. A reverse arc closes a short walk. -/
theorem separated (hn : ¬ Short A r) {f : ℕ → V} (hf : ∀ i < m,
    induced A S (f i) (f (i+1))) (hm : ∀ l, Walk (induced A S) (f 0) (f m) l → m ≤ l)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ m) (hr : j + 1 ≤ r) :
    CSS.gap A (f i) (f j) := by
  have p := segment hf (i := 0) (j := i) (by omega) (by omega)
  have q := segment hf (i := j) (j := m) hj (le_refl _)
  have t := forget (segment hf (i := i) (j := j) (by omega) hj)
  refine ⟨?_,?_,?_⟩
  · intro he
    rw [he] at q
    have := hm _ (append p q)
    omega
  · intro e
    have he : induced A S (f i) (f j) := by
      have hjm : j-1 < m := by omega
      have hy := (hf (j-1) hjm).2.1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hy
      exact ⟨(hf _ (by omega : i < m)).1,hy,e⟩
    have := hm _ (append (p.snoc he) q)
    omega
  · intro e
    exact shorten hn (t.snoc e) (by omega) (by omega)

theorem short_path (hn : ¬ Short A r) (hcap : Cap A S a) (hr : 2*a+1 ≤ r)
    (hx : x ∈ S) (h : ∃ l, Walk (induced A S) x y l) :
    ∃ l, l < 2*a ∧ Walk A x y l := by
  classical
  let m := Nat.find h
  have hw : Walk (induced A S) x y m := Nat.find_spec h
  refine ⟨m,?_,forget hw⟩
  by_contra! hl
  have hp := hcap.pos hx
  obtain ⟨f,h0,he,hf⟩ := hw
  have hm : ∀ l, Walk (induced A S) (f 0) (f m) l → m ≤ l := by
    rw [h0,he]
    exact fun _ h' => Nat.find_min' h h'
  let t := Finset.range (a+1)
  let g := fun i => f (2*i)
  have hg : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → CSS.gap A (g i) (g j) := by
    intro i hi j hj ne
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne ne with h' | h'
    · exact separated hn hf hm (by omega : 2*i+2 ≤ 2*j) (by omega) (by omega)
    · exact (CSS.gap_symm A _ _).mp
        (separated hn hf hm (by omega : 2*j+2 ≤ 2*i) (by omega) (by omega))
  have sub : t.image g ⊆ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi' := Finset.mem_range.mp hi
    exact target_mem (segment hf (i := 0) (j := 2*i) (by omega) (by omega)) (h0 ▸ hx)
  have hi : Independent A (t.image g) := by
    intro u hu v hv nev
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact (hg _ hi _ hj (fun he' => nev (he' ▸ rfl))).2.1
  have hc := hcap _ sub hi
  have inj : Set.InjOn g ↑t := by
    intro i hi j hj e
    by_contra ne
    exact (hg _ hi _ hj ne).1 e.symm
  rw [Finset.card_image_of_injOn inj, Finset.card_range] at hc
  omega

theorem path_sink (hn : ¬ Short A r) (hcap : Cap A S a) (hr : 2*a+1 ≤ r)
    (hx : x ∈ S) :
    ∃ y ∈ S, (∀ z ∈ S, ¬ A y z) ∧ ∃ l, l < 2*a ∧ Walk A x y l := by
  classical
  let R := fun u => S.filter fun v => ∃ l, Walk (induced A S) u v l
  have self (u : V) (hu : u ∈ S) : u ∈ R u :=
    Finset.mem_filter.mpr ⟨hu,0,stay _ _⟩
  have trans {u v : V} (h : v ∈ R u) : R v ⊆ R u := by
    intro w hw
    obtain ⟨_,_,p⟩ := Finset.mem_filter.mp h
    obtain ⟨hw',_,q⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw',_,append p q⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image (R x) (fun u => (R u).card) ⟨x,self x hx⟩
  obtain ⟨hy',hxy⟩ := Finset.mem_filter.mp hy
  refine ⟨y,hy',?_,short_path hn hcap hr hx hxy⟩
  intro z hz e
  have hyz : z ∈ R y := Finset.mem_filter.mpr ⟨hz,1,single ⟨hy',hz,e⟩⟩
  have he := Finset.eq_of_subset_of_card_le (trans hyz) (hm _ (trans hy hyz))
  have hzy : y ∈ R z := he.symm ▸ self y hy'
  obtain ⟨l,hl,p⟩ := short_path hn hcap hr hz (Finset.mem_filter.mp hzy).2
  exact shorten hn (p.snoc e) (by omega) (by omega)

end Hompe

end Chc
