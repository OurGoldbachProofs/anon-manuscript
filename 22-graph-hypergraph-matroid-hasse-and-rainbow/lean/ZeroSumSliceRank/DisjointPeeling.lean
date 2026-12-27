module
public import ZeroSumSliceRank.ColoredEquations

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {A E I : Type*} [DecidableEq A]

theorem peel (D : Finset A) (R : E → Prop) (S : E → Finset A) (b k : ℕ)
    (step : ∀ T ⊆ D, b < T.card → ∃ e, R e ∧ S e ⊆ T ∧ (S e).Nonempty ∧ (S e).card ≤ k) :
    ∃ F : Finset E, (∀ e ∈ F, R e ∧ S e ⊆ D) ∧ (F : Set E).PairwiseDisjoint S ∧
      D.card ≤ b + F.card * k := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.card ≤ b
    · exact ⟨∅, by simp, by simp, by simpa⟩
    obtain ⟨e, hr, hs, he, hk⟩ := step D Subset.rfl (by omega)
    obtain ⟨F, hf, hp, hn⟩ := ih _ (sdiff_ssubset hs he)
      (fun T hT => step T (hT.trans sdiff_subset))
    have hd (f) (hf' : f ∈ F) : Disjoint (S e) (S f) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hf f hf').2 hy)).2 hx
    have hne : e ∉ F := fun h' => he.ne_empty (disjoint_self.mp (hd e h'))
    refine ⟨insert e F, (forall_mem_insert _ _ _).mpr ⟨⟨hr, hs⟩,
      fun f h' => ⟨(hf f h').1, (hf f h').2.trans sdiff_subset⟩⟩, ?_, ?_⟩
    · rw [coe_insert]
      exact hp.insert fun f h' _ => hd f h'
    rw [card_insert_of_notMem hne, Nat.succ_mul]
    have := card_sdiff_add_card_eq_card hs
    omega

variable [Fintype I]

def Packed (D : Finset A) (P : (I → A) → Prop) (b : ℕ) : Prop :=
  ∃ F : Finset (I → A),
    (∀ x ∈ F, (P x ∧ ¬ConstantTuple x) ∧ univ.image x ⊆ D) ∧
    (F : Set (I → A)).PairwiseDisjoint (fun x => univ.image x) ∧
    D.card ≤ b + F.card * Fintype.card I

theorem packing (hi : 1 < Fintype.card I) (D : Finset A) (P : (I → A) → Prop) (b : ℕ)
    (diag : ∀ a ∈ D, P (fun _ => a))
    (bound : ∀ T ⊆ D, Induced T P → T.card ≤ b) : Packed D P b := by
  apply peel D (fun x => P x ∧ ¬ConstantTuple x) (fun x => univ.image x)
  intro T ht hn
  have hit : ∃ x, (∀ i, x i ∈ T) ∧ P x ∧ ¬ConstantTuple x := by
    by_contra! h
    apply hn.not_ge (bound T ht ?_)
    intro x hx
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    refine ⟨h x hx, fun e => ?_⟩
    have ex : x = fun _ => x i := funext fun j => e j i
    exact ex.symm ▸ diag (x i) (ht (hx i))
  obtain ⟨x,hx,h⟩ := hit
  exact ⟨x, h, image_subset_iff.mpr fun i _ => hx i,
    (card_pos.mp (show 0 < (univ : Finset I).card by simp; omega)).image x, card_image_le⟩

theorem field_packing {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (hi : 1 < Fintype.card I) (D : Finset A) (v : I → A → Fin n → K) (b : Fin n → K)
    (h : ∀ a ∈ D, ∑ i, v i a = b) :
    Packed D (fun x => (∑ i, v i (x i)) = b)
      (Fintype.card I * M (Fintype.card K) n (Fintype.card I)) :=
  packing hi D _ _ h (fun T _ => field_matching hi T v b)

theorem weighted_packing {p n : ℕ} [Fact p.Prime] (r : ℕ)
    (hi : 1 < Fintype.card I) (D : Finset A)
    (w : I → ZMod (p^r)) (v : I → A → Fin n → ZMod (p^r)) (b : Fin n → ZMod (p^r))
    (h : ∀ a ∈ D, ∑ i, w i • v i a = b) :
    Packed D (fun x => (∑ i, w i • v i (x i)) = b)
      (Fintype.card I * M (p^r) n (Fintype.card I)) :=
  packing hi D _ _ h (fun T _ => cyclic_matching r hi T (fun i a => w i • v i a) b)


variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [DecidableEq A] in
theorem dense_pair (X Y : Finset A) (f g : A → G) (hf : Set.InjOn f X)
    (hg : Set.InjOn g Y) (b : G) (h : Fintype.card G < X.card + Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, f x + g y = b := by
  classical
  let k := fun y => b - g y
  have hk : Set.InjOn k Y := fun _ hx _ hy e => hg hx hy (sub_right_injective e)
  have hi := card_union_add_card_inter (X.image f) (Y.image k)
  have hl := card_le_univ (X.image f ∪ Y.image k)
  rw [card_image_of_injOn hf, card_image_of_injOn hk] at hi
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (X.image f ∩ Y.image k).card)
  obtain ⟨hx,hy⟩ := mem_inter.mp ht
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',e⟩ := mem_image.mp hy
  exact ⟨x,hx',y,hy', eq_sub_iff_add_eq.mp e.symm⟩

theorem rainbow (m : ℕ) (D : Option (Option I) → Finset A)
    (v : Option (Option I) → A → G) (b : G)
    (hv : ∀ i, Set.InjOn (v i) (D i)) (hn : ∀ i, m ≤ (D i).card)
    (hp : Fintype.card G + 2*m ≤ (D none).card + (D (some none)).card + 1) :
    ∃ F : Finset (Option (Option I) → A), F.card = m ∧
      (∀ x ∈ F, (∀ i, x i ∈ D i) ∧ ∑ i, v i (x i) = b) ∧
      ∀ i, Set.InjOn (fun x : Option (Option I) → A => x i) F := by
  classical
  induction m generalizing D with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    choose y hy using fun i => card_pos.mp (show 0 < (D (some (some i))).card by
      have := hn (some (some i)); omega)
    obtain ⟨a,ha,c,hc,e⟩ := dense_pair _ _ _ _ (hv none) (hv (some none))
      (b - ∑ i, v (some (some i)) (y i)) (by omega)
    let x := fun i : Option (Option I) => i.elim a fun j => j.elim c y
    have hx (i) : x i ∈ D i := by
      rcases i with _|(_|i)
      · exact ha
      · exact hc
      exact hy i
    have hz : ∑ i, v i (x i) = b := by
      rw [Fintype.sum_option, Fintype.sum_option, ← add_assoc]
      exact eq_sub_iff_add_eq.mp e
    let E := fun i => (D i).erase (x i)
    have hn' (i) : m ≤ (E i).card := by
      unfold E
      rw [card_erase_of_mem (hx i)]
      exact Nat.le_sub_one_of_lt (hn i)
    obtain ⟨F,hF,hv',hi⟩ := ih E (fun i => (hv i).mono (coe_subset.mpr (erase_subset ..))) hn'
      (by unfold E; rw [card_erase_of_mem (hx _), card_erase_of_mem (hx _)]; omega)
    have ne (i) (f) (hf : f ∈ F) : f i ≠ x i := (mem_erase.mp ((hv' f hf).1 i)).1
    refine ⟨insert x F, by rw [card_insert_of_notMem (fun h => ne none x h rfl), hF],
      (forall_mem_insert ..).mpr ⟨⟨hx,hz⟩, fun f hf => ⟨fun i =>
        mem_of_mem_erase ((hv' f hf).1 i), (hv' f hf).2⟩⟩, ?_⟩
    intro i f hf g hg e'
    rcases mem_insert.mp hf with rfl | hf' <;> rcases mem_insert.mp hg with rfl | hg'
    · rfl
    · exact (ne i _ hg' e'.symm).elim
    · exact (ne i _ hf' e').elim
    exact hi i hf' hg' e'

end ZeroSumSliceRank
