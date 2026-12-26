import AlgebraicLifting.HStar.Central
import AlgebraicLifting.HStar.Stellar

/-! Interior edge growth by stellar insertions, with doubled vertices counted as loops. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Subdivision
variable {α ι : Type} [LinearOrder α] [Fintype α] [Fintype ι] {v : α → ι → ℝ}

def inside (v : α → ι → ℝ) (i : α) :=
  v i ∈ interior (convexHull ℝ (Set.range v))

/-- The first endpoint of each selected pair is interior.
The second endpoint may lie on the boundary. -/
def Edges (D : Subdivision v) (E : Finset (α → ℝ)) :=
  ∀ w ∈ E, D.good w ∧ ∃ i j, inside v i ∧ w = ray i + ray j

omit [Fintype α] in
theorem spoke_injective (x : α) : Function.Injective (fun i => ray x + ray i) := by
  intro i j h
  have he : ray i = ray j := add_left_cancel h
  by_contra hn
  have hh := congrFun he i
  simp [ray,hn] at hh

omit [Fintype α] in
theorem preserve_pair {i j : α} (hne : i ≠ j) {z : α → ℝ} (hi : 0 < z i)
    (hj : 0 < z j) (a b : α) (h : ray a + ray b ≠ ray i + ray j) :
    ∃ k, 0 < z k ∧ (ray a + ray b) k = 0 := by
  by_contra! hz
  have hm (k : α) (hk : 0 < z k) : k = a ∨ k = b := by
    by_contra! hn
    exact hz k hk (by simp [ray,hn.1,hn.2])
  apply h
  rcases hm i hi with rfl|rfl <;> rcases hm j hj with h' | h'
  · exact (hne h'.symm).elim
  · rw [h']
  · rw [h',add_comm]
  exact (hne h'.symm).elim

/-- In an interior stellar insertion the number of selected pairs increases
by at least d + 2. If an old edge is lost, the supporting face has codimension
at least one, so the neighboring cells supply an extra edge. -/
theorem grow_edges (hdim : 2 ≤ Fintype.card ι)
    (hinj : Function.Injective v) (D : Subdivision v) {E : Finset (α → ℝ)}
    (hE : Edges D E) {x : α} (hx : D.unused x) (hi : inside v x) :
    ∃ (D' : Subdivision v) (F : Finset (α → ℝ)), Edges D' F ∧
      (∀ j, j ≠ x → D.unused j → D'.unused j) ∧ E.card + (Fintype.card ι + 2) ≤ F.card := by
  classical
  have hx' : (1,v x) ∈ cone (liftMap v) := (lift_hull v _).mpr (interior_subset hi)
  obtain ⟨z,hz,he⟩ := D.cover _ hx'
  obtain ⟨p,hp,hsp,hc⟩ := D.large_coface hi hz he
  let s := univ.filter fun i => 0 < p i
  change Fintype.card ι + 1 ≤ s.card at hc
  let D' := stellar hx hz he
  let T := univ.filter fun i => D'.good (ray x + ray i)
  have hT : insert x s ⊆ T := by
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hi' with rfl|h
    · exact stellar_double hx hz he
    exact stellar_edge hinj hx hz he hp hsp (mem_filter.mp h).2
  let A := E.filter fun w => ∃ i, 0 < z i ∧ w i = 0
  let B := T.image fun k => ray x + ray k
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw'
    have h₀ := hx _ (hE _ (mem_filter.mp hw).1).1
    have h₁ : (0 : ℝ) ≤ ray k x := ray_nn _ _
    rw [Pi.add_apply,show ray x x = (1 : ℝ) by simp [ray]] at h₀
    linarith
  have hxs : x ∉ s := fun h => (mem_filter.mp h).2.ne' (hx _ hp)
  have hB : B.card = T.card := card_image_of_injective _ (spoke_injective x)
  refine ⟨D',A ∪ B,?_,fun _ hj h => stellar_unused hx hz he h hj,?_⟩
  · intro w hw
    rcases mem_union.mp hw with ha | hb
    · obtain ⟨ha',h⟩ := mem_filter.mp ha
      obtain ⟨hg,a,b,hai,rfl⟩ := hE _ ha'
      exact ⟨stellar_old hx hz he hg h,a,b,hai,rfl⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    exact ⟨(mem_filter.mp hk).2,x,k,hi,rfl⟩
  rw [card_union_of_disjoint hd,hB]
  have ht := card_le_card hT
  rw [card_insert_of_notMem hxs] at ht
  by_cases hf : ∃ i, 0 < p i ∧ z i = 0
  · obtain ⟨k,hk,hk'⟩ := hf
    obtain ⟨q,hq,hs,j,hqj,hpj⟩ := D.extra_ray hi hz he hp hk hk'
    have hjx : j ≠ x := fun e => hqj.ne' (e.symm ▸ hx _ hq)
    have hj : j ∉ insert x s := by simp [hjx,s,hpj]
    have hj' : j ∈ T := mem_filter.mpr ⟨mem_univ _,stellar_edge hinj hx hz he hq hs hqj⟩
    have ht' := card_le_card (insert_subset hj' hT)
    rw [card_insert_of_notMem hj,card_insert_of_notMem hxs] at ht'
    obtain ⟨a,hza,_⟩ := D.two_rays hinj hx hz he x
    obtain ⟨b,hzb,hba⟩ := D.two_rays hinj hx hz he a
    have hA : E.erase (ray a + ray b) ⊆ A := by
      intro w hw
      obtain ⟨hw',h⟩ := mem_erase.mp hw
      obtain ⟨_,i,j,_,rfl⟩ := hE _ h
      exact mem_filter.mpr ⟨h,preserve_pair hba.symm hza hzb i j hw'⟩
    have hA' := card_le_card hA
    rw [card_erase_eq_ite] at hA'
    split at hA' <;> omega
  have hA : E ⊆ A := by
    intro w hw
    refine mem_filter.mpr ⟨hw,?_⟩
    obtain ⟨_,i,j,_,rfl⟩ := hE _ hw
    by_contra! hn
    have hsub : s ⊆ {i,j} := by
      intro k hk
      by_contra h
      rw [mem_insert,mem_singleton,not_or] at h
      have hkz : 0 < z k := (show 0 ≤ z k from D.nonneg hz _).lt_of_ne
        (fun e => hf ⟨k,(mem_filter.mp hk).2,e.symm⟩)
      exact hn _ hkz (by simp [ray,h.1,h.2])
    have hb := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_singleton] at hb
    omega
  have := card_le_card hA
  omega

theorem radial_edges (hdim : 2 ≤ Fintype.card ι) (hinj : Function.Injective v) {o : α} (ho : inside v o)
    {S : Finset α} (hS : ∀ i, i ∈ S ↔ inside v i ∧ i ≠ o)
    (T : Finset α) (ht : T ⊆ S) :
    ∃ (D : Subdivision v) (E : Finset (α → ℝ)), Edges D E ∧
      (∀ j ∈ S, j ∉ T → D.unused j) ∧
      (univ \ S).card + (Fintype.card ι + 2) * T.card ≤ E.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨central v o,(univ \ S).image (fun i => ray o + ray i),?_,?_,?_⟩
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      refine ⟨central_edge hinj ho ?_,o,i,ho,rfl⟩
      by_cases hi' : i = o
      · exact .inl hi'
      exact .inr (fun hi'' => (mem_sdiff.mp hi).2 ((hS _).mpr ⟨hi'',hi'⟩))
    · intro j hj _
      exact central_unused ((hS _).mp hj).2 ((hS _).mp hj).1
    rw [card_empty,mul_zero,add_zero,card_image_of_injective _ (spoke_injective o)]
  | @insert x T hx ih =>
    have hxs := ht (mem_insert_self x T)
    obtain ⟨D,E,hE,hu,hc⟩ := ih (fun _ h => ht (mem_insert_of_mem h))
    obtain ⟨D',F,hF,hu',hc'⟩ := grow_edges hdim hinj D hE (hu _ hxs hx) ((hS _).mp hxs).1
    refine ⟨D',F,hF,?_,?_⟩
    · intro j hj hj'
      rw [mem_insert,not_or] at hj'
      exact hu' j hj'.1 (hu j hj hj'.2)
    rw [card_insert_of_notMem hx,mul_add,mul_one,← add_assoc]
    exact (Nat.add_le_add_right hc _).trans hc'

/-- For a finite point configuration spanning its own convex hull, the
number of distinct interior-to-arbitrary sums is at least
N + (d+1)(I-1), where N counts all points and I counts interior points. -/
theorem interior_edges (hdim : 2 ≤ Fintype.card ι) (hinj : Function.Injective v) {o : α} (ho : inside v o)
    {I : Finset α} (hI : ∀ i, i ∈ I ↔ inside v i) :
    ∃ (D : Subdivision v) (E : Finset (α → ℝ)), Edges D E ∧
      Fintype.card α + (Fintype.card ι + 1) * I.card ≤ E.card + (Fintype.card ι + 1) := by
  let S := I.erase o
  have hS (i : α) : i ∈ S ↔ inside v i ∧ i ≠ o := by rw [mem_erase,hI,and_comm]
  obtain ⟨D,E,hE,_,hc⟩ := radial_edges hdim hinj ho hS S (Subset.refl S)
  refine ⟨D,E,hE,?_⟩
  have hsum := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at hsum
  have hi : I.card = S.card + 1 := (card_erase_add_one ((hI o).mpr ho)).symm
  rw [hi,mul_add,mul_one]
  rw [show Fintype.card ι + 2 = Fintype.card ι + 1 + 1 from rfl,add_mul,one_mul] at hc
  omega

end AlgebraicLifting.HStar
