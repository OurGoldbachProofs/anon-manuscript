import AlgebraicLifting.HStarV7.Partition
import AlgebraicLifting.HStarV7.RefineSpecial

/-! Near a new interior point the signs of all coordinates off its
supporting face may be prescribed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open Filter Topology
open scoped Classical

variable {α β ι : Type} [Fintype β] [Fintype ι] {F : Frame β ι} {v : ι → ℤ}

theorem two_positive (hv : ∀ j, F.vertices j ≠ v) (h : 0 ≤ F.coord (vertex v)) :
    2 ≤ (posRays (F.coord (vertex v))).card := by
  have ex (i : β) : ∃ j, 0 < F.coord (vertex v) j ∧ j ≠ i := by
    by_contra! hn
    have hz (j : β) (hj : j ≠ i) : F.coord (vertex v) j = 0 :=
      le_antisymm (not_lt.mp fun hj' => hj (hn j hj')) (h j)
    have hs : (∑ j, F.coord (vertex v) j) = 1 := F.height _
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ => hz j)] at hs
    have he := reconstruction F (vertex v)
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
      rw [hz j hj,zero_smul]),hs,one_smul] at he
    apply hv i
    funext j
    exact_mod_cast (show (F.vertices i j : ℝ) = (v j : ℝ) from congrFun (congrArg Prod.snd he) j)
  let _ := F.vertices_exist
  obtain ⟨i,hi,_⟩ := ex (Classical.arbitrary β)
  obtain ⟨j,hj,hji⟩ := ex i
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hi⟩,
    _,mem_filter.mpr ⟨mem_univ _,hj⟩,hji.symm⟩

theorem sign_room {C : Set (Space ι)} (hc : vertex v ∈ interior C)
    (h : 0 ≤ F.coord (vertex v)) (hn : 2 ≤ (posRays (F.coord (vertex v))).card)
    {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ Fintype.card ι) :
    let z := F.coord (vertex v)
    (interior {p | p ∈ interior C ∧ 0 < p.1 ∧ outside z (F.coord p) < k ∧
      k < outside z (F.coord p) + (posRays z).card}).Nonempty := by
  let z := F.coord (vertex v)
  let S := univ.filter fun i => z i = 0
  have hs : S.card + (posRays z).card = Fintype.card ι + 1 := by
    rw [← F.size,←card_univ,add_comm]
    have he : S = univ.filter fun i => ¬0 < z i := by
      ext i
      simp only [S,mem_filter,mem_univ,true_and,not_lt]
      exact ⟨fun e => e.le,fun e => le_antisymm e (h i)⟩
    rw [he]
    exact card_filter_add_card_filter_not _
  change 2 ≤ (posRays z).card at hn
  obtain ⟨E,he,hk⟩ := exists_subset_card_eq
    (show k+1-(posRays z).card ≤ S.card by omega)
  let w : β → ℝ := fun i => if i ∈ E then -1 else 1
  let R : Set (Space ι) := interior C ∩ {p | 0 < p.1}
  have hr : IsOpen R := isOpen_interior.inter (isOpen_lt continuous_const continuous_fst)
  have hp : vertex v ∈ R := ⟨hc,show (0:ℝ) < 1 from one_pos⟩
  have ht : Tendsto (fun r : ℝ => vertex v + r • F.coord.symm w) (𝓝[>] 0) (𝓝 (vertex v)) := by
    simpa using ((show Continuous (fun r : ℝ => vertex v + r • F.coord.symm w)
      by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r,hr',hr₀⟩ := ((ht.eventually (hr.mem_nhds hp)).and self_mem_nhdsWithin).exists
  let p := vertex v + r • F.coord.symm w
  have hs' : ∀ᶠ x in 𝓝 p, ∀ i, z i = 0 → ((F.coord x i < 0) ↔ i ∈ E) := by
    apply eventually_all.mpr
    intro i
    by_cases hz : z i = 0
    · have hc' : Continuous (fun x => F.coord x i) :=
        (continuous_apply i).comp F.coord.toLinearMap.continuous_of_finiteDimensional
      have h' : F.coord p i = r * w i := by
        rw [show p = _ from rfl,map_add,map_smul,F.coord.apply_symm_apply,Pi.add_apply,
          Pi.smul_apply,smul_eq_mul,show F.coord (vertex v) i = 0 from hz,zero_add]
      change 0 < r at hr₀
      by_cases hi : i ∈ E
      · have h'' : F.coord p i < 0 := by simp [h',w,hi,hr₀]
        filter_upwards [(hc'.tendsto _).eventually (gt_mem_nhds h'')] with x hx _
        exact iff_of_true hx hi
      have h'' : 0 < F.coord p i := by simp [h',w,hi,hr₀]
      filter_upwards [(hc'.tendsto _).eventually (lt_mem_nhds h'')] with x hx _
      exact iff_of_false (not_lt.mpr (le_of_lt hx)) hi
    exact Eventually.of_forall fun _ hi => (hz hi).elim
  refine ⟨p,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hs',hr.mem_nhds (show p ∈ R from hr')] with x hx hxr
  have he' : outside z (F.coord x) = E.card := by
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => (hx i h.1).mp h.2,fun hi =>
      ⟨(mem_filter.mp (he hi)).2,(hx i (mem_filter.mp (he hi)).2).mpr hi⟩⟩
  change x ∈ interior C ∧ 0 < x.1 ∧ outside z (F.coord x) < k ∧
    k < outside z (F.coord x) + (posRays z).card
  exact ⟨hxr.1,hxr.2,by omega,by omega⟩


namespace Mesh
variable {A : (α → ℝ) →ₗ[ℝ] Space ι} {M : (ι → ℤ) → Prop} (T : Mesh A M)

theorem perturb (S : Set (Space ι)) (hs : (interior S).Nonempty) :
    ∃ p ∈ interior S, T.generic p := by
  let I := Σ x, T.J x
  let f (i : I) : Space ι →ₗ[ℝ] ℝ :=
    (LinearMap.proj i.2).comp (T.F i.1).coord.toLinearMap
  obtain ⟨p,hp,hg⟩ := avoid_subspaces (fun i => (f i).ker) hs
  refine ⟨p,hp,fun x i h => ?_⟩
  let j : I := ⟨x,i⟩
  have he : f j = 0 := LinearMap.ker_eq_top.mp (hg j h)
  have hz : f j ((T.F x).coord.symm (fun _ => 1)) = 1 := by
    change (T.F x).coord ((T.F x).coord.symm (fun _ => 1)) i = _
    rw [LinearEquiv.apply_symm_apply]
  rw [he,LinearMap.zero_apply] at hz
  exact zero_ne_one hz

theorem perturb_both (U : Mesh A M) (S : Set (Space ι)) (hs : (interior S).Nonempty) :
    ∃ p ∈ S, T.generic p ∧ U.generic p := by
  obtain ⟨p,hp,hg⟩ := T.perturb S hs
  have ht : ∀ᶠ q in 𝓝 p, T.generic q := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun q => (T.F x).coord q i) :=
      (continuous_apply i).comp (T.F x).coord.toLinearMap.continuous_of_finiteDimensional
    exact (hc.tendsto p).eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      (hg x i))
  obtain ⟨q,hq,hq'⟩ := U.perturb (S ∩ {q | T.generic q})
    ⟨p,mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp hp) ht)⟩
  exact ⟨q,(interior_subset hq).1,(interior_subset hq).2,hq'⟩

variable {q : Space ι}

def contribution (x : T.X) (v : ι → ℤ) (q : Space ι) (k : ℕ) :=
  ∑ a : Piece (T.F x) v, special a.frame (M ∘ a.frame.vertices) q k

theorem contribution_ge (x : T.X) (hm : M v) (h : 0 ≤ (T.F x).coord (vertex v))
    (hg : (T.refineAt v hm).generic q) (k : ℕ) :
    let z := (T.F x).coord (vertex v)
    let j := outside z ((T.F x).coord q)
    special (T.F x) (T.label x) q k +
      (if j < k ∧ k < j + (posRays z).card then 1 else 0) ≤ T.contribution x v q k := by
  let z := (T.F x).coord (vertex v)
  let G := fun i : posRays z => (Piece.cut h i).frame
  have hc (i : posRays z) : Stellar.replaceAt (T.F x) (G i) z i.val := by
    intro p
    unfold G
    rw [Piece.frame_cut]
    change exchange (T.F x) v i p i = _ ∧ ∀ j, j ≠ i.val → exchange (T.F x) v i p j = _
    exact ⟨by simp [exchange,z,Stellar.slope],fun j hj => by simp [exchange,hj,z,Stellar.slope]⟩
  have ht (i : posRays z) (j : T.J x) : (G i).coord q j ≠ 0 := hg ⟨x,Piece.cut h i⟩ j
  have hi : Function.Injective (Piece.cut h) := fun i j he =>
    Subtype.ext (Option.some.inj (congrArg Subtype.val he))
  let f (a : Piece (T.F x) v) := special a.frame (M ∘ a.frame.vertices) q k
  refine (Stellar.special_growth (m := T.label x) (k := k) h (T.marked x v hm h) hc ht).trans ?_
  have he (i : posRays z) : M ∘ (G i).vertices = (fun j => T.label x j ∨ j = i.val) := by
    funext j
    simp only [Function.comp_apply,G,Piece.frame_cut]
    change M (Function.update (T.F x).vertices i.val v j) = _
    by_cases hj : j = i.val
    · simp [hj,hm]
    simp [hj,label]
  rw [show T.contribution x v q k = ∑ a, f a from rfl]
  calc
    _ = ∑ i : posRays z, f (Piece.cut h i) :=
      sum_congr rfl fun i _ => by rw [←he i]
    _ = ∑ a ∈ univ.image (Piece.cut h), f a := (sum_image hi.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem contribution_else (x : T.X) (h : ¬ 0 ≤ (T.F x).coord (vertex v)) (k : ℕ) :
    special (T.F x) (T.label x) q k ≤ T.contribution x v q k := by
  unfold contribution
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Piece.stay h)))
  rw [Piece.frame_stay]
  exact le_rfl

theorem step (hm : M v) (hv : T.unused v) (hi : vertex v ∈ interior (cone A))
    (hq : T.direction q) {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ Fintype.card ι) :
    ∃ p, (T.refineAt v hm).direction p ∧ T.mass q k < (T.refineAt v hm).mass p k := by
  obtain ⟨x,hx⟩ := T.cover _ hi (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨p,⟨hp,hp',he⟩,hg,hg'⟩ :=
    T.perturb_both (T.refineAt v hm) _ (sign_room hi hx (two_positive (hv x) hx) hl hu)
  refine ⟨p,⟨hp,hp',hg'⟩,?_⟩
  rw [T.mass_independent hq (show T.direction p from ⟨hp,hp',hg⟩)]
  have hsum : (T.refineAt v hm).mass p k = ∑ y, T.contribution y v p k :=
    Fintype.sum_sigma (fun a : Σ y, Piece (T.F y) v =>
      special a.2.frame (M ∘ a.2.frame.vertices) p k)
  rw [hsum,mass]
  refine sum_lt_sum (fun y _ => ?_) ⟨x,mem_univ _,?_⟩
  · by_cases h : 0 ≤ (T.F y).coord (vertex v)
    · exact (Nat.le_add_right _ _).trans (T.contribution_ge y hm h hg' k)
    exact T.contribution_else y h k
  have e := T.contribution_ge x hm hx hg' k
  dsimp only at e
  rw [ite_eq_left he] at e
  exact e

theorem many (U : Finset (ι → ℤ))
    (hw : ∀ u ∈ U, M u ∧ T.unused u ∧ vertex u ∈ interior (cone A))
    (hq : T.direction q) {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ Fintype.card ι) :
    ∃ (S : Mesh A M) (p : Space ι), S.direction p ∧ T.mass q k + U.card ≤ S.mass p k := by
  induction U using Finset.induction_on generalizing T q with
  | empty => exact ⟨T,q,hq,by simp⟩
  | insert v U hv ih =>
    obtain ⟨hm,hm',hi⟩ := hw v (mem_insert_self _ _)
    obtain ⟨p,hp,hg⟩ := T.step hm hm' hi hq hl hu
    have hw' : ∀ u ∈ U, M u ∧ (T.refineAt v hm).unused u ∧ vertex u ∈ interior (cone A) := by
      intro u hu
      obtain ⟨hm₁,h₁,h₂⟩ := hw u (mem_insert_of_mem hu)
      exact ⟨hm₁,T.still_unused hm h₁ (fun e => hv (e.symm ▸ hu)),h₂⟩
    obtain ⟨S,r,hr,he⟩ := ih (T.refineAt v hm) hw' hp
    refine ⟨S,r,hr,?_⟩
    rw [card_insert_of_notMem hv]
    omega

end Mesh

end AlgebraicLifting.HStarV7
