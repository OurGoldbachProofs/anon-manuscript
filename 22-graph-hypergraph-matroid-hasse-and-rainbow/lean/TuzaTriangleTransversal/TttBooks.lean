import TuzaTriangleTransversal.TttGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E] {P A F : Family E} {t r u : Finset E}

theorem Packs.away (hp : Packs P) (hr : r ∈ P) : Disjoint r (supp (P.erase r)) := by
  refine (Finset.disjoint_biUnion_right ..).mpr fun s hs => ?_
  exact hp hr (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1.symm

def Alone (t r : Finset E) (P : Family E) : Prop :=
  ¬ Disjoint t r ∧ Disjoint t (supp (P.erase r))

def Pairs (A P : Family E) : Prop :=
  ∀ t ∈ A, ∃ r ∈ P, t ≠ r ∧ Alone t r P

theorem Alone.apart (h : Alone t r P) (hu : u ∈ P) (hn : u ≠ r) : Disjoint t u :=
  h.2.mono_right (part_supp (Finset.mem_erase.mpr ⟨hn,hu⟩))

theorem cannot_double (hf : Proper F) (hs : P ⊆ F) (hp : Packs P) (ep : P.card = nu F)
    (hr : r ∈ P) (ht : t ∈ F) (hu : u ∈ F)
    (dt : Disjoint t (supp (P.erase r))) (du : Disjoint u (supp (P.erase r))) :
    ¬ Disjoint t u := by
  intro h
  have hb : t ∉ insert u (P.erase r) := by
    have hd : Disjoint t (supp (insert u (P.erase r))) := by
      rw [supp_insert, Finset.disjoint_union_right]
      exact ⟨h,dt⟩
    exact fun hmem => (hf.sub (Finset.insert_subset hu ((Finset.erase_subset ..).trans hs))).self
      t hmem hd
  have ha : u ∉ P.erase r := fun hmem =>
    (hf.sub ((Finset.erase_subset ..).trans hs)).self u hmem du
  have hx := pack_le (Finset.insert_subset ht (Finset.insert_subset hu
    ((Finset.erase_subset ..).trans hs))) (((hp.sub (Finset.erase_subset r P)).add du).add
      (C := t) (by rw [supp_insert, Finset.disjoint_union_right]; exact ⟨h,dt⟩))
  rw [Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem ha,
    Finset.card_erase_of_mem hr] at hx
  omega

theorem pairs_unique (hf : Proper F) (hs : P ⊆ F) (hp : Packs P) (ep : P.card = nu F)
    (ha : A ⊆ F) (pa : Packs A) (hr : r ∈ P) (ht : t ∈ A) (hu : u ∈ A)
    (dt : Alone t r P) (du : Alone u r P) : t = u := by
  by_contra hn
  exact cannot_double hf hs hp ep hr (ha ht) (ha hu) dt.2 du.2 (pa ht hu hn)

theorem single_pairs (hs : P ⊆ F) (hp : Packs P)
    (hh : ∀ t ∈ F, t.card = 3)
    (hi : ∀ t ∈ A, (t ∩ supp P).card = 1) : Pairs A P := by
  intro t ht
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (hi t ht)
  obtain ⟨het,hep⟩ := Finset.mem_inter.mp (he.symm ▸ (Finset.mem_singleton_self e) :
    e ∈ t ∩ supp P)
  obtain ⟨r,hr,her⟩ := mem_supp.mp hep
  refine ⟨r,hr,?_,Finset.not_disjoint_iff.mpr ⟨e,het,her⟩,?_⟩
  · intro h
    subst r
    have := hi t ht
    rw [Finset.inter_eq_left.mpr (part_supp hr), hh t (hs hr)] at this
    contradiction
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hm := Finset.mem_inter.mpr ⟨hx,supp_mono (Finset.erase_subset r P) hy⟩
    rw [he,Finset.mem_singleton] at hm
    subst x
    exact Finset.disjoint_left.mp (hp.away hr) her hy

variable {V : Type} [DecidableEq V]
variable {B Q H W : Family (Edge V)}

theorem switch_cover (hb : Triangles B) (hq : Triangles Q)
    (pb : Packs B) (pq : Packs Q) (pair : Pairs Q B)
    (uniq : ∀ r ∈ B, ∀ t ∈ Q, ∀ u ∈ Q, Alone t r B → Alone u r B → t = u) :
    ∃ C : Finset (Edge V), C.card + Q.card ≤ 3 * B.card ∧
      ∀ J, Triangle J → Disjoint J C →
        ∃ Z ⊆ B ∪ Q, Packs Z ∧ Z.card = B.card ∧ Disjoint J (supp Z) := by
  induction Q using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨supp B,by simp [hb.total pb],fun _ _ hd =>
      ⟨B,Finset.subset_union_left,pb,rfl,hd⟩⟩
  | @insert t Q hn ih =>
    have ht := Finset.mem_insert_self t Q
    obtain ⟨r,hr,ne,ar⟩ := pair t ht
    have ss := Finset.subset_insert t Q
    have diff : ∀ u ∈ Q, ∀ v ∈ B, Alone u v B → v ≠ r := by
      intro u hu v hv au eq
      subst v
      exact hn ((uniq r hr t ht u (ss hu) ar au).symm ▸ hu)
    have p' : Pairs Q (B.erase r) := by
      intro u hu
      obtain ⟨v,hv,hne,av⟩ := pair u (ss hu)
      refine ⟨v,Finset.mem_erase.mpr ⟨diff u hu v hv av,hv⟩,hne,av.1,
        av.2.mono_right (supp_mono (Finset.erase_subset_erase _ (Finset.erase_subset ..)))⟩
    have un : ∀ u ∈ Q, ∀ v ∈ B.erase r, Alone u v (B.erase r) → Alone u v B := by
      intro u hu v hv av
      obtain ⟨w,hw,_,aw⟩ := pair u (ss hu)
      by_cases h : v = w
      · exact h.symm ▸ aw
      exact (av.1 (aw.apart (Finset.mem_erase.mp hv).2 h)).elim
    obtain ⟨C,hC,avoid⟩ := ih (hb.sub (Finset.erase_subset ..)) (hq.sub ss)
      (pb.sub (Finset.erase_subset ..)) (pq.sub ss) p' (by
        intro v hv x hx y hy ax ay
        exact uniq v (Finset.mem_erase.mp hv).2 x (ss hx) y (ss hy)
          (un x hx v hv ax) (un y hy v hv ay))
    obtain ⟨D,hD,block⟩ := book_pair (hq t ht) (hb r hr) ne ar.1
    refine ⟨C ∪ D,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hn]
      rw [Finset.card_erase_of_mem hr] at hC
      have := Finset.card_union_le C D
      have : 0 < B.card := Finset.card_pos.mpr ⟨r,hr⟩
      omega
    intro J hj hd
    obtain ⟨Z,hz,pz,cz,dz⟩ := avoid J hj (hd.mono_right Finset.subset_union_left)
    have dr : Disjoint r (supp Q) := by
      refine (Finset.disjoint_biUnion_right ..).mpr fun u hu => ?_
      obtain ⟨v,hv,_,av⟩ := pair u (ss hu)
      exact (av.apart hr (diff u hu v hv av).symm).symm
    have dt : Disjoint t (supp Q) := by
      simpa [hn] using pq.away ht
    have pick : ∃ w ∈ B ∪ insert t Q, Disjoint J w ∧ Disjoint w (supp Z) := by
      have hsub := supp_mono hz
      rw [supp_union] at hsub
      by_cases hh : Disjoint J t
      · exact ⟨t,Finset.mem_union_right _ ht,hh,
          (Finset.disjoint_union_right.mpr ⟨ar.2,dt⟩).mono_right hsub⟩
      · exact ⟨r,Finset.mem_union_left _ hr,by
          by_contra h
          exact block J hj hh h (hd.mono_right Finset.subset_union_right),
          (Finset.disjoint_union_right.mpr ⟨pb.away hr,dr⟩).mono_right hsub⟩
    obtain ⟨w,hw,dw,dz'⟩ := pick
    have hsub : Z ⊆ B ∪ insert t Q :=
      hz.trans (Finset.union_subset_union (Finset.erase_subset ..) ss)
    have wh : w ∉ Z := by
      intro h
      have hw' : Triangle w := (Finset.mem_union.mp hw).elim (hb w) (hq w)
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < w.card by rw [hw'.size]; decide)
      exact Finset.disjoint_left.mp dz' hx (part_supp h hx)
    refine ⟨insert w Z,Finset.insert_subset hw hsub,pz.add dz',?_,?_⟩
    · rw [Finset.card_insert_of_notMem wh,cz,Finset.card_erase_add_one hr]
    · rw [supp_insert,Finset.disjoint_union_right]
      exact ⟨dw,dz⟩

theorem book_bound (hh : Triangles H) (hs : B ⊆ H) (pb : Packs B) (eb : B.card = nu H)
    (ha : Q ⊆ H) (pq : Packs Q) (pr : Pairs Q B)
    (hw : Triangles W) (hm : ∀ Z ⊆ H, Packs Z → Z.card = nu H → Hits (supp Z) W) :
    tau W + Q.card ≤ 3 * B.card := by
  obtain ⟨C,hc,h⟩ := switch_cover (hh.sub hs) (hh.sub ha) pb pq pr
    (fun _ hr _ ht _ hu => pairs_unique hh.proper hs pb eb ha pq hr ht hu)
  have hit : Hits C W := by
    intro J hj d
    obtain ⟨Z,hz,pz,e,dz⟩ := h J (hw J hj) d
    exact hm Z (hz.trans (Finset.union_subset hs ha)) pz (e.trans eb) J hj dz
  exact (Nat.add_le_add_right (cover_le hit) _).trans hc

end TuzaTriangleTransversal
