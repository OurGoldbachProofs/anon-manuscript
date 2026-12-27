import BergeFulkersonAndCubicMatchingSystems.BfmMazDelete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! A square with its four external edges. The external neighbours
of adjacent corners are distinct, while opposite corners are allowed
to share their external neighbour. -/

variable {V E : Type} {G : Graph V E}

structure Square (G : Graph V E) where
  u : V
  v : V
  w : V
  z : V
  a : E
  b : E
  c : E
  d : E
  ha : Link G u a v
  hb : Link G v b w
  hc : Link G w c z
  hd : Link G z d u
  uw : u ≠ w
  vz : v ≠ z

def Square.Out (S : Square G) (t : V) : Prop :=
  t ≠ S.u ∧ t ≠ S.v ∧ t ≠ S.w ∧ t ≠ S.z

theorem Square.independent (S : Square G) : IndependentEdges G S.b S.d := by
  intro x hb hd
  have h₁ := (S.hb.inc x).mp hb
  have h₂ := (S.hd.inc x).mp hd
  have ha := S.ha.ne
  have hc := S.hc.ne
  have hu := S.uw
  have hv := S.vz
  grind

theorem Square.inner_distinct (S : Square G) :
    S.a ≠ S.b ∧ S.a ≠ S.c ∧ S.a ≠ S.d ∧ S.b ≠ S.c ∧ S.b ≠ S.d ∧ S.c ≠ S.d := by
  have hac : S.a ≠ S.c := fun h =>
    ((S.ha.inc S.w).mp (h.symm ▸ S.hc.first)).elim S.uw.symm S.hb.ne.symm
  exact ⟨S.ha.rev.apart S.hb S.uw,hac,S.ha.apart S.hd.rev S.vz,
    S.hb.rev.apart S.hc S.vz,S.independent.ne,S.hc.rev.apart S.hd S.uw.symm⟩

theorem Square.no_inner (S : Square G) {x : V} (hx : S.Out x) {e : E} (he : Inc G e x) :
    e ≠ S.a ∧ e ≠ S.b ∧ e ≠ S.c ∧ e ≠ S.d := by
  have h₁ := S.ha.inc x
  have h₂ := S.hb.inc x
  have h₃ := S.hc.inc x
  have h₄ := S.hd.inc x
  unfold Out at hx
  grind

structure Wings (S : Square G) where
  p : {v // S.Out v}
  q : {v // S.Out v}
  r : {v // S.Out v}
  s : {v // S.Out v}
  A : E
  B : E
  C : E
  D : E
  hA : Link G S.u A p.val
  hB : Link G S.v B q.val
  hC : Link G S.w C r.val
  hD : Link G S.z D s.val
  pq : p ≠ q
  rs : r ≠ s
  hu : AtVertex G S.u S.a S.d A
  hv : AtVertex G S.v S.a S.b B
  hw : AtVertex G S.w S.b S.c C
  hz : AtVertex G S.z S.c S.d D

theorem Minimal.wings [Fintype V] [Finite E] (h : Minimal G) (S : Square G) :
    Nonempty (Wings S) := by
  obtain ⟨p,A,hA,hpv,hpz,hu⟩ := Link.wing h.simple S.ha S.hd.rev S.vz
  obtain ⟨q,B,hB,hqu,hqw,hv⟩ := Link.wing h.simple S.ha.rev S.hb S.uw
  obtain ⟨r,C,hC,hrv,hrz,hw⟩ := Link.wing h.simple S.hb.rev S.hc S.vz
  obtain ⟨s,D,hD,hsw,hsu,hz⟩ := Link.wing h.simple S.hc.rev S.hd S.uw.symm
  have hpw : p ≠ S.w := fun he => h.no_triangle S.ha S.hb (he ▸ hA.rev)
  have hqz : q ≠ S.z := fun he => h.no_triangle S.hb S.hc (he ▸ hB.rev)
  have hru : r ≠ S.u := fun he => h.no_triangle S.hc S.hd (he ▸ hC.rev)
  have hsv : s ≠ S.v := fun he => h.no_triangle S.hd S.ha (he ▸ hD.rev)
  have hpq : p ≠ q := fun he => h.no_triangle S.ha hB (he ▸ hA.rev)
  have hrs : r ≠ s := fun he => h.no_triangle S.hc hD (he ▸ hC.rev)
  exact ⟨⟨⟨p,hA.ne.symm,hpv,hpw,hpz⟩,⟨q,hqu,hB.ne.symm,hqw,hqz⟩,
    ⟨r,hru,hrv,hC.ne.symm,hrz⟩,⟨s,hsu,hsv,hsw,hD.ne.symm⟩,A,B,C,D,hA,hB,hC,hD,
    fun he => hpq (congrArg Subtype.val he),fun he => hrs (congrArg Subtype.val he),
    hu,hv,hw,hz⟩⟩

variable {S : Square G}

theorem Wings.only (W : Wings S) {x : V} (hx : S.Out x) :
    (Inc G W.A x ↔ x = W.p.val) ∧ (Inc G W.B x ↔ x = W.q.val) ∧
    (Inc G W.C x ↔ x = W.r.val) ∧ (Inc G W.D x ↔ x = W.s.val) := by
  rw [W.hA.inc, W.hB.inc, W.hC.inc, W.hD.inc]
  unfold Square.Out at hx
  grind

theorem Wings.distinct (W : Wings S) :
    W.A ≠ W.B ∧ W.A ≠ W.C ∧ W.A ≠ W.D ∧ W.B ≠ W.C ∧ W.B ≠ W.D ∧ W.C ≠ W.D := by
  have ha := W.hA.inc S.v
  have hb := W.hA.inc S.w
  have hc := W.hA.inc S.z
  have hd := W.hB.inc S.w
  have he := W.hB.inc S.z
  have hf := W.hC.inc S.z
  have hB := W.hB.first
  have hC := W.hC.first
  have hD := W.hD.first
  have h₁ := S.ha.ne
  have h₂ := S.hb.ne
  have h₃ := S.hc.ne
  have h₄ := S.hd.ne
  have h₅ := S.uw
  have h₆ := S.vz
  have hp := W.p.property
  have hq := W.q.property
  have hr := W.r.property
  unfold Square.Out at hp hq hr
  grind

theorem Wings.exterior (W : Wings S) {k : E}
    (hn : k ≠ S.a ∧ k ≠ S.b ∧ k ≠ S.c ∧ k ≠ S.d)
    (he : k ≠ W.A ∧ k ≠ W.B ∧ k ≠ W.C ∧ k ≠ W.D) :
    S.Out (G.left k) ∧ S.Out (G.right k) := by
  have hu := W.hu k
  have hv := W.hv k
  have hw := W.hw k
  have hz := W.hz k
  unfold Inc at hu hv hw hz
  unfold Square.Out
  grind

end Bfm.Maz
