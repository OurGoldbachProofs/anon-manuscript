import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeMetric
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a x y z : V}
variable {p r : Equiv.Perm V} {h n : ℕ} {f : ℕ → V}

theorem treeArmMetric (ht : G.IsTree) (hu : H.IsTree)
    (hv : valence G a = 1) (hw : valence H (p a) = 1) (hp : TreeCardMap G H a p)
    (hx : G.Adj a x) (hz : H.Adj (p a) (p z)) {w : G.Walk x z} (hb : w.IsPath) :
    (∀ i ≤ w.length, w.getVert i ≠ a) ∧
    (∀ i ≤ w.length, G.dist a (w.getVert i) = i + 1) ∧
    (∀ i ≤ w.length, H.dist (p a) (p (w.getVert i)) = w.length - i + 1) := by
  have hza : z ≠ a := fun e => hz.ne (congrArg p e.symm)
  have hne (i : ℕ) (_ : i ≤ w.length) : w.getVert i ≠ a := fun e =>
    treeLeafAvoid ht hv hx.ne.symm hza hb (e ▸ w.getVert_mem_support i)
  refine ⟨hne, ?_, ?_⟩
  · intro i hi
    rw [treeLeafStep ht hv hx (hne _ hi), ← treeMetricPath ht (hb.take i),
      SimpleGraph.Walk.take_length, inf_eq_left.mpr hi]
  · intro i hi
    rw [treeLeafStep hu hw hz (p.injective.ne (hne _ hi)),
      ← treeMetricCard ht hu hv hp hza (hne _ hi), SimpleGraph.dist_comm,
      ← treeMetricPath ht (hb.drop i), SimpleGraph.Walk.drop_length]

theorem treeArmShellStep (ht : G.IsTree) (sg : ∀ k ≤ h, treeShell G a k = 1)
    (hg : ∀ i ≤ n, G.dist a (f i) = i + 1)
    (i : ℕ) (hi : i < n) (hd : i + 1 < h) (hy : y ≠ a) (he : G.Adj (f i) y) :
    (0 < i ∧ f (i - 1) = y) ∨ f (i + 1) = y := by
  have h₁ := ht.dist_eq_dist_add_one_of_adj a he
  rw [hg _ hi.le] at h₁
  rcases h₁ with e|e
  · have hn : G.dist a y ≠ 0 := fun h => hy ((treeMetricZero ht _ _).mp h).symm
    have hx := (treeShellSingleton _ _ _).mp (sg i (by omega))
    exact Or.inl ⟨by omega, hx.unique (by rw [hg _ (by omega)]; omega) (by omega)⟩
  · have hx := (treeShellSingleton _ _ _).mp (sg (i + 2) hd)
    exact Or.inr (hx.unique (hg _ hi) e)

-- Only the midpoint can have additional neighbours. Reversal fixes that point.
theorem treeArmNoBranch (ht : G.IsTree) (hu : H.IsTree) (hp : TreeCardMap G H a p)
    (sg : ∀ k ≤ h, treeShell G a k = 1) (sh : ∀ k ≤ h, treeShell H (p a) k = 1)
    (hg : ∀ i ≤ n, G.dist a (f i) = i + 1)
    (hh : ∀ i ≤ n, H.dist (p a) (p (f i)) = n - i + 1)
    (hne : ∀ i ≤ n, f i ≠ a) (hbound : n + 1 < 2 * h)
    (i : ℕ) (hi : i ≤ n) (hm : i ≠ n - i) (hy : y ≠ a) (he : G.Adj (f i) y) :
    (0 < i ∧ f (i - 1) = y) ∨ (i < n ∧ f (i + 1) = y) := by
  by_cases hleft : i < n - i
  · have hl : i < n := by omega
    rcases treeArmShellStep ht sg hg i hl (by omega) hy he with e|e
    · exact Or.inl e
    · exact Or.inr ⟨hl,e⟩
  let g (j : ℕ) := p (f (n - j))
  have hg' (j : ℕ) (hj : j ≤ n) : H.dist (p a) (g j) = j + 1 := by
    rw [show g j = p (f (n - j)) from rfl, hh _ (Nat.sub_le _ _), Nat.sub_sub_self hj]
  have he' : H.Adj (g (n - i)) (p y) := by
    unfold g
    rw [Nat.sub_sub_self hi]
    exact (hp _ _ (hne _ hi) hy).mp he
  rcases treeArmShellStep hu sh hg' (n - i) (by omega) (by omega) (p.injective.ne hy) he' with
    ⟨hj,e⟩ | e
  · unfold g at e
    rw [show n - (n - i - 1) = i + 1 by omega] at e
    exact Or.inr ⟨by omega, p.injective e⟩
  · unfold g at e
    rw [show n - (n - i + 1) = i - 1 by omega] at e
    exact Or.inl ⟨by omega, p.injective e⟩

omit [Fintype V] in
theorem treeArmPreserve (hr : ∀ i ≤ n, r (f i) = f (n - i))
    (hx : ∀ v, (∀ i ≤ n, f i ≠ v) → r v = v)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1)))
    (hrail : ∀ i ≤ n, i ≠ n - i → ∀ y, y ≠ a → G.Adj (f i) y →
      (0 < i ∧ f (i - 1) = y) ∨ (i < n ∧ f (i + 1) = y))
    (h₁ : x ≠ a) (h₂ : y ≠ a) (e : G.Adj x y) : G.Adj (r x) (r y) := by
  have move (u v : V) (hm : r u ≠ u) (hv : v ≠ a) (he : G.Adj u v) : G.Adj (r u) (r v) := by
    have mem : ∃ i ≤ n, f i = u := by
      by_contra! h
      exact hm (hx u h)
    obtain ⟨i,hi,rfl⟩ := mem
    have hm' : i ≠ n - i := fun h => hm ((hr i hi).trans (congrArg f h.symm))
    rcases hrail i hi hm' v hv he with ⟨hleft,rfl⟩ | ⟨hright,rfl⟩
    · have hs := (treeMirror_step hr hadj (i - 1) (by omega)).symm
      rwa [Nat.sub_add_cancel hleft] at hs
    · exact treeMirror_step hr hadj i hright
  by_cases h : r x = x
  · by_cases k : r y = y
    · rwa [h,k]
    · exact (move y x k h₁ e.symm).symm
  · exact move x y h h₂ e

theorem treeArmMirror (ht : G.IsTree) (hu : H.IsTree)
    (hv : valence G a = 1) (hw : valence H (p a) = 1) (hp : TreeCardMap G H a p)
    (hm : dartMass G = dartMass H)
    (sg : ∀ k ≤ h, treeShell G a k = 1) (sh : ∀ k ≤ h, treeShell H (p a) k = 1)
    (bound : ∀ z, H.Adj (p a) (p z) → G.dist a z < 2 * h) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨x,hx⟩ := (G.degree_pos_iff_exists_adj a).mp
    (by rw [← valence_degree, hv]; decide)
  obtain ⟨z',hz⟩ := (H.degree_pos_iff_exists_adj (p a)).mp
    (by rw [← valence_degree, hw]; decide)
  obtain ⟨z,rfl⟩ := p.surjective z'
  obtain ⟨w,hb⟩ := ht.connected.exists_isPath x z
  obtain ⟨hne,hg,hh⟩ := treeArmMetric ht hu hv hw hp hx hz hb
  have hn : w.length + 1 < 2 * h := by
    have he := hg w.length le_rfl
    rw [w.getVert_length] at he
    rw [← he]
    exact bound z hz
  have hi (i : ℕ) (h₁ : i ≤ w.length) (j : ℕ) (h₂ : j ≤ w.length)
      (e : w.getVert i = w.getVert j) : i = j := hb.getVert_injOn h₁ h₂ e
  obtain ⟨r,hr,hout,inv⟩ := treeMirror hi
  have hra := hout a hne
  have hrx : r x = z := by
    have he := hr 0 (Nat.zero_le _)
    rwa [w.getVert_zero,Nat.sub_zero,w.getVert_length] at he
  have move : TreeCardMap G H a (r.trans p) := by
    have rail := fun i hi' hmi y =>
      treeArmNoBranch (y := y) ht hu hp sg sh hg hh hne hn i hi' hmi
    have gmove (u v) (hu' : u ≠ a) (hv' : v ≠ a) (e : G.Adj u v) : G.Adj (r u) (r v) :=
      treeArmPreserve hr hout (fun _ hj => w.adj_getVert_succ hj) rail hu' hv' e
    have rn (u) (he : u ≠ a) : r u ≠ a := fun e => he (r.injective (e.trans hra.symm))
    intro u v hu' hv'
    rw [Equiv.trans_apply,Equiv.trans_apply,← hp _ _ (rn u hu') (rn v hv')]
    exact ⟨gmove _ _ hu' hv',fun e => by
      simpa only [inv] using gmove _ _ (rn u hu') (rn v hv') e⟩
  apply treeJoinCenter hm move
  intro b he
  rw [← treeLeafUnique hv hx he,Equiv.trans_apply,Equiv.trans_apply,hra,hrx]
  exact hz

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {x y a b z : V} {k : ℕ}

def treeQuiet (G : SimpleGraph V) (a : V) : Prop :=
  ∀ v, (treeParts G).Rel a v → ¬(treeParts G).active v

theorem treeQuietValue (ht : G.IsTree) (hd : 5 ≤ treeD G)
    (ea : treeE G a = treeD G) (ha : treeQuiet G a)
    (x : V) : treeE G x = max (G.dist a x) (treeD G - G.dist a x) := by
  have h := treeE_half ht x
  have hi := treeE_cross ht a x
  have hj := treeE_tri ht a x
  by_cases hc : treeD G = 2 * treeE G x
  · omega
  by_cases hr : (treeParts G).Rel a x
  · obtain ⟨v,hv,he⟩ := treeE_extend ht hd x
    have har := (treeValid ht).eqv.trans hr (treeE_same (by omega) he)
    have hb : ¬ treeGood G a := fun e => ha a (.inl rfl) ⟨treeE_tip ht hd ea,e⟩
    have hb' : ¬ treeGood G v := fun e => ha v har ⟨hv,e⟩
    have hva := treeBadUnique ht hd hb har (treeBadValue ht hb')
    rw [hva,SimpleGraph.dist_comm (u := x) (v := a)] at he
    omega
  · have := treeCrossExact ht hr
    omega

theorem treeShellExists (ht : G.IsTree) (ea : treeE G a = treeD G)
    (hk : k ≤ treeD G) : ∃ x, G.dist a x = k := by
  obtain ⟨b,hb⟩ := treeE_attain G a
  obtain ⟨w,hw,he⟩ := (ht.connected a b).exists_path_of_dist
  refine ⟨w.getVert k,?_⟩
  rw [← treeMetricPath ht (hw.take k),SimpleGraph.Walk.take_length,he,hb,ea,inf_eq_left.mpr hk]

omit [Fintype V] in
theorem treeShellShort (ht : G.IsTree) (hk : G.dist a x = G.dist a y)
    (he : G.dist x y ≤ 1) : x = y := by
  rcases Nat.eq_zero_or_pos (G.dist x y) with h|h
  · exact (treeMetricZero ht _ _).mp h
  have := ht.dist_eq_dist_add_one_of_adj a (SimpleGraph.dist_eq_one_iff_adj.mp
    (le_antisymm he h))
  omega

theorem treeQuietShell (ht : G.IsTree) (hd : 5 ≤ treeD G)
    (ea : treeE G a = treeD G) (ha : treeQuiet G a)
    (k : ℕ) (hk : 2*k ≤ treeD G + 1) : treeShell G a k = 1 := by
  obtain ⟨x,hx⟩ := treeShellExists ht ea (show k ≤ treeD G by omega)
  apply (treeShellSingleton _ _ _).mpr
  refine ⟨x,hx,fun y hy => treeShellShort ht (hy.trans hx.symm) ?_⟩
  have h₁ := treeQuietValue ht hd ea ha x
  have h₂ := treeQuietValue ht hd ea ha y
  have hf := treeE_trans ht y a x
  rw [SimpleGraph.dist_comm (u := y) (v := a)] at hf
  omega

theorem treeQuietFar (ht : G.IsTree) (hd : 5 ≤ treeD G)
    (ea : treeE G a = treeD G) (ha : treeQuiet G a)
    (hz : G.dist a z = treeD G) (hm : ∀ v, (treeParts G).active v → (treeParts G).Rel z v)
    (h : treeD G = 2*k) : treeShell G a (k+1) = 1 := by
  have eq := (treeValid ht).eqv
  have step (x : V) (hx : G.dist a x = k+1) :
      treeE G x = k+1 ∧ (treeParts G).Rel z x := by
    have hh := treeQuietValue ht hd ea ha x
    have he : treeE G x = k+1 := by omega
    refine ⟨he,?_⟩
    obtain ⟨v,hv,ev⟩ := treeE_extend ht hd x
    have rx := treeE_same (by omega) ev
    have nx : ¬(treeParts G).Rel a x := by
      rintro (rfl|r)
      · rw [SimpleGraph.dist_self] at hx
        omega
      simp only [treeParts] at r
      omega
    by_cases ez : z = v
    · exact ez.symm ▸ eq.symm rx
    have na : a ≠ v := fun e => nx (e.symm ▸ eq.symm rx)
    exact eq.trans (hm v ⟨hv,a,z,na,ez,hz⟩) (eq.symm rx)
  obtain ⟨x,hx⟩ := treeShellExists ht ea (show k+1 ≤ treeD G by omega)
  refine (treeShellSingleton _ _ _).mpr ⟨x,hx,fun y hy => ?_⟩
  obtain ⟨ex,rx⟩ := step x hx
  obtain ⟨ey,ry⟩ := step y hy
  rcases eq.trans (eq.symm ry) rx with e|e
  · exact e
  simp only [treeParts] at e
  exact treeShellShort ht (hy.trans hx.symm) (by omega)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {x y a b z : V} {k : ℕ}

theorem treeQuietAttach (ht : G.IsTree) (hu : H.IsTree) (hd : 5 ≤ treeD G)
    (hz : G.dist a z = treeD G) (hs : treeQuiet G z)
    (hv : valence G a = 1) (p : Equiv.Perm V) (hp : TreeCardMap G H a p)
    (hw : valence H (p a) = 1) (ha : H.Adj (p a) (p z))
    (h : treeD G = 2*k) : treeShell H (p a) (k+1) = 1 := by
  have he := (treeShellSingleton _ _ _).mp (treeQuietShell ht hd
    (treeE_top (SimpleGraph.dist_comm.trans hz)) hs k (by omega))
  obtain ⟨x,hx,huniq⟩ := he
  have hxa : x ≠ a := by
    rintro rfl
    rw [SimpleGraph.dist_comm,hz] at hx
    omega
  have hza : z ≠ a := fun e => ha.ne (congrArg p e.symm)
  have ev (t : V) (hne : t ≠ a) : H.dist (p a) (p t) = G.dist z t + 1 := by
    rw [treeLeafStep hu hw ha (p.injective.ne hne), treeMetricCard ht hu hv hp hza hne]
  refine (treeShellSingleton _ _ _).mpr ⟨p x,(ev _ hxa).trans (by rw [hx]),?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := p.surjective y
  have hv' : v ≠ a := by rintro rfl; rw [SimpleGraph.dist_self] at hy; omega
  rw [ev _ hv'] at hy
  exact congrArg p (huniq v (by omega))

def treeMulti (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ v, (treeParts G).active v ∧ ¬(treeParts G).Rel x v

theorem treeOnePart (hn : 3 ≤ Fintype.card V) (ht : G.IsTree) (hu : H.IsTree)
    (hd : 5 ≤ treeD G) (hl : treeD G + 1 < Fintype.card V) (hs : SameVDeck G H)
    (hm : ¬treeMulti G) : Nonempty (G ≃g H) := by
  unfold treeMulti at hm
  push Not at hm
  obtain ⟨u,hm⟩ := hm
  have eq := (treeValid ht).eqv
  obtain ⟨a,ea,hnr⟩ : ∃ a, treeE G a = treeD G ∧ ¬(treeParts G).Rel u a := by
    obtain ⟨x,y,h⟩ := treeD_attain ht
    by_cases hx : (treeParts G).Rel u x
    · exact ⟨y,treeE_top (SimpleGraph.dist_comm.trans h),
        fun hy => treeE_opposite hd h (eq.trans (eq.symm hx) hy)⟩
    · exact ⟨x,treeE_top h,hx⟩
  have hqa : treeQuiet G a := fun v r hv => hnr (eq.trans (hm v hv) (eq.symm r))
  have hv := treeE_tip ht hd ea
  obtain ⟨q,hq⟩ := hs
  obtain ⟨p,_,hp⟩ := hq a
  have hs : SameVDeck G H := ⟨q,hq⟩
  have hc : CardIso G H a (p a) := ⟨p,rfl,hp⟩
  have hw := (deletedDegree hn hs hc).symm.trans hv
  have ew (k : ℕ) (h : k ≤ treeD G) := treeLeafShell hn ht hs hv hc
    (show k + 1 < Fintype.card V by omega)
  let b := (treeD G + 1) / 2
  have hb : ∀ k ≤ b, treeShell G a k = 1 := fun k hk =>
    treeQuietShell ht hd ea hqa k (by unfold b at hk; omega)
  by_cases h : ∀ z, H.Adj (p a) (p z) → G.dist a z < 2*b
  · exact treeArmMirror ht hu hv hw hp (sameMass hn hs) hb
      (fun k hk => (ew k (by unfold b at hk; omega)).symm.trans (hb k hk)) h
  push Not at h
  obtain ⟨z,hz,hle⟩ := h
  have hle' := treeBound G a z
  have he : treeD G = 2*b := by unfold b at hle ⊢; omega
  have had : G.dist a z = treeD G := by omega
  have next : treeShell G a (b+1) = 1 := by
    by_cases hr : (treeParts G).Rel u z
    · exact treeQuietFar ht hd ea hqa had (fun v e => eq.trans (eq.symm hr) (hm v e)) he
    have hqz : treeQuiet G z := fun v r e => hr (eq.trans (hm v e) (eq.symm r))
    exact (ew (b+1) (by omega)).trans (treeQuietAttach ht hu hd had hqz hv p hp hw hz he)
  have hc' (k) (hk : k ≤ b+1) : treeShell G a k = 1 := by
    rcases Nat.eq_or_lt_of_le hk with rfl|h
    · exact next
    exact hb k (by omega)
  exact treeArmMirror ht hu hv hw hp (sameMass hn hs) hc'
    (fun k hk => (ew k (by omega)).symm.trans (hc' k hk))
    (fun v _ => by have := treeBound G a v; omega)

end GraphReconstructionDeckAndAlgebraicSystems
