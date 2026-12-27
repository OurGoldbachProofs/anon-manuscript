import BergeFulkersonAndCubicMatchingSystems.BfmMazLinks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Contract a triangle. Lift the value of each exterior edge to
the opposite edge of the triangle. This also handles the complete
graph on four vertices. -/

variable {V E : Type} {G : Graph V E} {u v w : V} {a b c : E}

theorem triangle_cross (f : V → Bool) (hf : ∀ x, f x = true ↔ x = u ∨ x = v ∨ x = w)
    (ha : Link G u a v) (hb : Link G v b w) (hc : Link G w c u)
    {A B C : E} (hu : AtVertex G u a c A) (hv : AtVertex G v a b B)
    (hw : AtVertex G w b c C) (he : Cross G f A) (hi : Cross G f B)
    (hj : Cross G f C) : ThreeCut G f (A,B,C) := by
  have hna : ¬ Cross G f a := by rw [ha.cross, (hf u).mpr (Or.inl rfl), (hf v).mpr (Or.inr (Or.inl rfl))]; simp
  have hnb : ¬ Cross G f b := by rw [hb.cross, (hf v).mpr (Or.inr (Or.inl rfl)), (hf w).mpr (Or.inr (Or.inr rfl))]; simp
  have hnc : ¬ Cross G f c := by rw [hc.cross, (hf w).mpr (Or.inr (Or.inr rfl)), (hf u).mpr (Or.inl rfl)]; simp
  have hA := (hu A).mpr (Or.inr (Or.inr rfl))
  have hB := (hv B).mpr (Or.inr (Or.inr rfl))
  have hC := (hw C).mpr (Or.inr (Or.inr rfl))
  have dd : ∀ k, Cross G f k → ∀ x y, Inc G k x → Inc G k y →
      f x = true → f y = true → x = y := by
    intro k hk x y hx hy hx' hy'
    exact hk.unique (hx'.trans hy'.symm) hx hy
  have fu : f u = true := (hf u).mpr (Or.inl rfl)
  have fv : f v = true := (hf v).mpr (Or.inr (Or.inl rfl))
  have fw : f w = true := (hf w).mpr (Or.inr (Or.inr rfl))
  refine ⟨⟨fun (h : A = B) => ha.ne (dd A he u v hA (h.symm ▸ hB) fu fv),
    fun (h : A = C) => hc.ne.symm (dd A he u w hA (h.symm ▸ hC) fu fw),
    fun (h : B = C) => hb.ne (dd B hi v w hB (h.symm ▸ hC) fv fw)⟩, ?_⟩
  intro k
  change Cross G f k ↔ k = A ∨ k = B ∨ k = C
  constructor
  · intro h
    obtain ⟨x,y,hxy,hx,_⟩ := (cross_iff_some G f k).mp h
    have hk := hxy.first
    rcases (hf x).mp hx with rfl | rfl | rfl
    · have ht := (hu k).mp hk
      grind
    · have ht := (hv k).mp hk
      grind
    · have ht := (hw k).mp hk
      grind
  · grind

theorem triangle_lift (f : V → Bool) (hf : ∀ x, f x = true ↔ x = u ∨ x = v ∨ x = w)
    (ha : Link G u a v) (hb : Link G v b w) (hc : Link G w c u)
    {A B C : E} (hu : AtVertex G u a c A) (hv : AtVertex G v a b B)
    (hw : AtVertex G w b c C) (ht : ThreeCut G f (A,B,C))
    {m : Fin 6 → E → ℕ} (dm : Double m) (hm : OnSide G f false m)
    (hs : ∀ i, degree (m i) (A,B,C) = 1) : BF G := by
  classical
  let g := fun k => if k = a then C else if k = b then A else if k = c then B else k
  have eq : ∀ k, Cross G f k → g k = k := by
    intro k hk
    have hna : ¬ Cross G f a := by rw [ha.cross, (hf u).mpr (Or.inl rfl), (hf v).mpr (Or.inr (Or.inl rfl))]; simp
    have hnb : ¬ Cross G f b := by rw [hb.cross, (hf v).mpr (Or.inr (Or.inl rfl)), (hf w).mpr (Or.inr (Or.inr rfl))]; simp
    have hnc : ¬ Cross G f c := by rw [hc.cross, (hf w).mpr (Or.inr (Or.inr rfl)), (hf u).mpr (Or.inl rfl)]; simp
    unfold g
    grind
  have hA := eq A ((ht.2 A).mpr (Or.inl rfl))
  have hB := eq B ((ht.2 B).mpr (Or.inr (Or.inl rfl)))
  have hC := eq C ((ht.2 C).mpr (Or.inr (Or.inr rfl)))
  have h₁ : g a = C := by simp [g]
  have h₂ : g b = A := by simp [g, hb.apart ha.rev hc.ne]
  have h₃ : g c = B := by simp [g, hc.rev.apart ha hb.ne.symm, hc.apart hb.rev ha.ne]
  refine ⟨fun i e => m i (g e), ?_, fun e => dm _⟩
  intro i x
  have hsum : m i A + m i B + m i C = 1 := hs i
  by_cases hx : f x = true
  · rcases (hf x).mp hx with rfl | rfl | rfl
    · rw [hu.degree]
      simp only [h₁,h₃,hA]
      omega
    · rw [hv.degree]
      simp only [h₁,h₂,hB]
      omega
    · rw [hw.degree]
      simp only [h₂,h₃,hC]
      omega
  · have hk : ∀ e, occurs e (G.star x) → g e = e := by
      intro e he
      have hi : Inc G e x := (G.incident x e).mp he
      have hax := ha.inc x
      have hbx := hb.inc x
      have hcx := hc.inc x
      have hn := hf x
      unfold g
      grind
    unfold degree
    simp only [hk _ (Or.inl rfl),hk _ (Or.inr (Or.inl rfl)),hk _ (Or.inr (Or.inr rfl))]
    exact hm i x (Bool.not_eq_true _ ▸ hx)

theorem Minimal.no_triangle [Fintype V] [Finite E] (h : Minimal G) (ha : Link G u a v)
    (hb : Link G v b w) (hc : Link G w c u) : False := by
  classical
  obtain ⟨p,A,hp,hpv,hpw,hu⟩ := Link.wing h.simple ha hc.rev hb.ne
  obtain ⟨q,B,hq,hqu,hqw,hv⟩ := Link.wing h.simple ha.rev hb hc.ne.symm
  obtain ⟨r,C,hr,hrv,hru,hw⟩ := Link.wing h.simple hb.rev hc ha.ne.symm
  let f := fun x => decide (x = u ∨ x = v ∨ x = w)
  have hf : ∀ x, f x = true ↔ x = u ∨ x = v ∨ x = w := by simp [f]
  have hA : Cross G f A := by rw [hp.cross]; simp [f,hp.ne.symm,hpv,hpw]
  have hB : Cross G f B := by rw [hq.cross]; simp [f,hq.ne.symm,hqu,hqw]
  have hC : Cross G f C := by rw [hr.cross]; simp [f,hr.ne.symm,hrv,hru]
  have ht := triangle_cross _ hf ha hb hc hu hv hw hA hB hC
  obtain ⟨m,dm,hm,hs⟩ := h.three_side ht false ⟨u,v,by simp [f],by simp [f],ha.ne⟩
  exact h.fails (triangle_lift _ hf ha hb hc hu hv hw ht dm hm hs)

end Bfm.Maz
