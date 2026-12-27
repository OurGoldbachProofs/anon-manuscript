import PosetBalanceOneThird.PboBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section

variable {α : Type*}
abbrev Frame (α : Type*) := List α × List α

def joinAt (z : α) (p : Frame α) : List α := p.1 ++ z :: p.2.reverse

def attach (b : Bool) (a : α) (p : Frame α) : Frame α :=
  if b then (p.1,a :: p.2) else (a :: p.1,p.2)

theorem attach_inj {b : Bool} {a c : α} {p q : Frame α}
    (h : attach b a p = attach b c q) : a = c ∧ p = q := by
  cases p; cases q; cases b <;> simp [attach] at h ⊢ <;> tauto

theorem detach {b : Bool} {ds : List Bool} {p : Frame α}
    (h : p.1.length = (b::ds).count false) (g : p.2.length = (b::ds).count true) :
    ∃ a q, p = attach b a q ∧ q.1.length = ds.count false ∧ q.2.length = ds.count true := by
  rcases p with ⟨l,r⟩
  cases b
  · cases l <;> simp at h g
    exact ⟨_,(_,r),rfl,h,g⟩
  cases r <;> simp at h g
  exact ⟨_,(l,_),rfl,h,g⟩

theorem join_attach (z : α) (b : Bool) (a : α) (p : Frame α) :
    joinAt z (attach b a p) = if b then joinAt z p ++ [a] else a :: joinAt z p := by
  cases b <;> simp [joinAt,attach]

variable [PartialOrder α]

/-- Earlier letters are distinct and cannot be strictly above later letters. -/
def forward (a b : α) : Prop := a ≠ b ∧ ¬ b < a

def extension (s : Finset α) (l : List α) : Prop :=
  (∀ a, a ∈ l ↔ a ∈ s) ∧ l.Pairwise forward

theorem extension_nodup {s : Finset α} {l : List α} (h : extension s l) : l.Nodup :=
  h.2.imp (fun p => p.1)


theorem join_order (z : α) (b : Bool) (a : α) (p : Frame α) :
    (joinAt z (attach b a p)).Pairwise forward ↔
      (joinAt z p).Pairwise forward ∧ a ∉ joinAt z p ∧
      ∀ v ∈ joinAt z p, ¬ blocks (b,a) v := by
  rw [join_attach]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.pairwise_cons,
    List.pairwise_append,List.mem_singleton,forward,blocks] <;>
    grind

variable [DecidableEq α]

theorem join_step {s : Finset α} {z : α} (hz : z ∉ s) {b : Bool} {a : α} {p : Frame α} :
    extension (insert z s) (joinAt z (attach b a p)) ↔
      ready z s (b,a) ∧ extension (insert z (s.erase a)) (joinAt z p) := by
  have hm (v : α) : v ∈ joinAt z (attach b a p) ↔ v = a ∨ v ∈ joinAt z p := by
    rw [join_attach]; cases b <;> simp [or_comm]
  have hzp : z ∈ joinAt z p := by simp [joinAt]
  have hself : ¬ blocks (b,a) a := by cases b <;> simp [blocks]
  simp only [extension,hm,join_order,ready,Finset.mem_insert,Finset.mem_erase]
  grind

theorem extension_length {s : Finset α} {l : List α} (h : extension s l) :
    l.length = s.card := by
  have e : l.toFinset = s := Finset.ext (fun a => by simpa using h.1 a)
  rw [← e,List.toFinset_card_of_nodup (extension_nodup h)]

variable [DecidableLT α] [Fintype α]

def frames (z : α) : List Bool → Finset α → Finset (Frame α)
  | [], _ => {([],[])}
  | b::ds, s => (Finset.univ.filter fun a => ready z s (b,a)).biUnion fun a =>
      (frames z ds (s.erase a)).image (attach b a)

theorem frame_count (z : α) (s : Finset α) (ds : List Bool) :
    ((frames z ds s).card : ℝ) = countPath z s ds := by
  induction ds generalizing s with
  | nil => simp [frames,countPath,paths]
  | cons b ds ih =>
    rw [frames,Finset.card_biUnion]
    · rw [Nat.cast_sum]
      have ei (a : α) := Finset.card_image_of_injective (frames z ds (s.erase a))
        (show Function.Injective (attach b a) from fun _ _ h => (attach_inj h).2)
      simp only [ei, ih, Finset.sum_filter, countPath, List.map_cons, paths, step,
        Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> simp [point,cut]
    intro a _ c _ hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hp
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hq
    exact hn (attach_inj (hx.trans hy.symm)).1

theorem frame_spec {z : α} {s : Finset α} (ds : List Bool)
    (hz : z ∉ s) (hl : ds.length = s.card) (p : Frame α) :
    p ∈ frames z ds s ↔ extension (insert z s) (joinAt z p) ∧
      p.1.length = ds.count false ∧ p.2.length = ds.count true := by
  induction ds generalizing s p with
  | nil =>
    have he : s = ∅ := Finset.card_eq_zero.mp hl.symm
    rcases p with ⟨l,r⟩
    subst s
    simp only [frames, Finset.mem_singleton, Prod.mk.injEq, List.count_nil,
      List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp [extension,joinAt]
    exact And.right
  | cons b ds ih =>
    rw [List.length_cons] at hl
    have tail (a : α) (ha : ready z s (b,a)) :=
      ih (s := s.erase a) (fun h => hz (Finset.mem_of_mem_erase h))
        (by rw [Finset.card_erase_of_mem ha.1]; omega)
    rw [frames,Finset.mem_biUnion]
    constructor
    · rintro ⟨a,ha,h⟩
      have hr := (Finset.mem_filter.mp ha).2
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨he,hf,hg⟩ := (tail a hr q).mp hq
      refine ⟨(join_step hz).mpr ⟨hr,he⟩,?_⟩
      cases b <;> simp [attach,hf,hg]
    rintro ⟨he,hf,hg⟩
    obtain ⟨a,q,rfl,hu,hv⟩ := detach hf hg
    obtain ⟨hr,hq⟩ := (join_step hz).mp he
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,
      Finset.mem_image.mpr ⟨q,(tail a hr q).mpr ⟨hq,hu,hv⟩,rfl⟩⟩

end
end PosetBalanceOneThird
