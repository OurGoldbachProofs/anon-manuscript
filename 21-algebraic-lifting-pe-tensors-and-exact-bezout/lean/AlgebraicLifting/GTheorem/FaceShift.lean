import AlgebraicLifting.GTheorem.Flags

/-! Translate the origin to the relative interior of the chosen face. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ} {B : TopFan s o}
variable {I J H R : Finset (Idx d)} {j : Idx d} {a : Word d (Index s)}
variable {T : Type} [Fintype T]
variable {p : ChamberPolar B.D} {A : T → Tuple d (Index s)} {x : T → ℝ}

theorem FreeFace.normalize (f : FreeFace B J a) (v : Row s → ℝ) :
    ∃ z, ∀ i ∈ J.image a, B.D.L i z = v i := by
  obtain ⟨y,hy,ha⟩ := f.2
  obtain ⟨z,hz⟩ := independent_active B.mem hy (fun i => v i)
  refine ⟨z,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact congrFun hz ⟨_,ha j hj⟩

theorem FreeFace.center (f : FreeFace B J a) :
    ∃ z, ∀ i, 0 ≤ B.h i - B.D.L i z ∧
      (0 < B.h i - B.D.L i z ↔ i ∉ J.image a) := by
  obtain ⟨y,hy,ha⟩ := f.2
  obtain ⟨v,hv⟩ := independent_active B.mem hy
    (fun i => if i.val ∈ J.image a then 0 else -1)
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ B.h i - B.D.L i (y+t • v) ∧
      (0 < B.h i - B.D.L i (y+t • v) ↔ i ∉ J.image a) := by
    rw [eventually_all]
    intro i
    by_cases hi : B.D.L i y = B.h i
    · have hh : B.D.L i v = if i ∈ J.image a then 0 else -1 := congrFun hv ⟨i,hi⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [map_add,map_smul,smul_eq_mul,hi,hh]
      by_cases he : i ∈ J.image a <;> simp [he,ht,ht.le]
    have hn : i ∉ J.image a := by
      intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact hi (ha k hk)
    have hc : Continuous (fun t : ℝ => B.D.L i (y+t • v)) := by fun_prop
    have hl := hc.continuousAt.eventually_lt (continuousAt_const (y := B.h i))
      (x₀ := (0 : ℝ)) (by simpa using lt_of_le_of_ne (hy i) hi)
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with t ht
    exact ⟨(sub_pos.mpr ht).le,iff_of_true (sub_pos.mpr ht) hn⟩
  exact ⟨_,all.exists.choose_spec⟩

theorem expand (p : ChamberPolar B.D) (A : T → Tuple d (Index s)) (x : T → ℝ)
    (hj : j ∉ I) (W : Tuple d (Index s)) (v : Row s → ℝ) (z : V d) :
    input p A I x (update W j v) =
      ∑ i, (v i - B.D.L i z) * input p A I x (update W j (atom i)) := by
  have e (t : T) (w : Row s → ℝ) : I.piecewise (A t) (update W j w) =
      update (I.piecewise (A t) W) j w := by
    funext k
    by_cases he : k = j <;> simp [he,hj,piecewise]
  unfold input
  simp only [e,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [mul_left_comm (_ - _ : ℝ) (x t),← mul_sum]
  congr 1
  let w := fun i => B.D.L i z
  have he := p.T.map_update_sub (I.piecewise (A t) W) j v w
  rw [p.translate,sub_zero] at he
  rw [← he,expand_slot]
  rfl

theorem free_of_nonzero (h : ¬ ZeroOn p A I J ∅ a x) (hij : Disjoint I J)
    (ha : Set.InjOn a (J : Set (Idx d))) : FreeFace B J a := by
  unfold ZeroOn at h
  push Not at h
  obtain ⟨W,hw,_,hne⟩ := h
  unfold input at hne
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hne
  have e (i : Idx d) (hi : i ∉ Jᶜ) :
      I.piecewise (A t) W i = atom (a i) := by
    have hm := not_not.mp (mt mem_compl.mpr hi)
    rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.mp hij hm),hw _ hm]
  obtain ⟨w,hu,he⟩ := pure_witness p _ _ (mul_ne_zero_iff.mp ht).2 a e
  obtain ⟨y,hy,hz⟩ := p.support _ B.mem w hu
  refine ⟨ha,y,hy.1,fun i hi => ?_⟩
  rw [← he i (by simp [hi])]
  exact hz i

theorem update_inj (ha : Set.InjOn a (J : Set (Idx d))) (hj : j ∉ J)
    {i : Row s} (hi : i ∉ J.image a) :
    Set.InjOn (update a j i) (↑(insert j J) : Set (Idx d)) := by
  intro k hk l hl he
  rcases mem_insert.mp hk with rfl|hkm
  · rcases mem_insert.mp hl with rfl|hl
    · rfl
    have hn : l ≠ k := fun h => hj (h ▸ hl)
    rw [update_self,update_of_ne hn] at he
    exact (hi (mem_image.mpr ⟨l,hl,he.symm⟩)).elim
  have hn : k ≠ j := fun h => hj (h ▸ hkm)
  rw [update_of_ne hn] at he
  rcases mem_insert.mp hl with rfl|hl
  · rw [update_self] at he
    exact (hi (mem_image.mpr ⟨k,hkm,he⟩)).elim
  rw [update_of_ne (show l ≠ j from fun h => hj (h ▸ hl))] at he
  exact ha hkm hl he

theorem ZeroOn.child (e : Frame I J H R) (hj : j ∈ H) (hz : ZeroOn p A I J H a x)
    (i : Row s) : Primitive p A I (insert j J) (H.erase j) R (update a j i) x := by
  intro k hk W hW hw
  simp only [e.rest,Finset.mem_sdiff,mem_union] at hk
  have hkI : k ∉ I := by tauto
  have hkJ : k ∉ J := by tauto
  have hkH : k ∉ H := by tauto
  have hjI := disjoint_right.mp e.ih hj
  have hjJ := disjoint_right.mp e.jh hj
  let τ := Equiv.swap j k
  have ht (l) (hl : l ≠ j) (hl' : l ≠ k) : τ l = l := Equiv.swap_apply_of_ne_of_ne hl hl'
  have h : input p A I x (W ∘ τ) = 0 := by
    apply hz
    · intro l hl
      have hn : l ≠ j := fun h => hjJ (h ▸ hl)
      rw [comp_apply,ht _ hn (fun h => hkJ (h ▸ hl)),hW l (mem_insert_of_mem hl),update_of_ne hn]
    intro l hl
    by_cases he : l = j
    · subst l
      rw [comp_apply,show τ j = k from Equiv.swap_apply_left _ _]
      exact hw _ (mem_insert_self _ _)
    rw [comp_apply,ht _ he (fun h => hkH (h ▸ hl))]
    exact hw _ (mem_insert_of_mem (mem_erase.mpr ⟨he,hl⟩))
  refine Eq.trans ?_ h
  exact sum_congr rfl fun t _ => congrArg (x t * ·) (by
    rw [← p.perm (I.piecewise (A t) W) τ]
    apply congrArg p.T
    funext l
    by_cases hl : l ∈ I
    · rw [ht l (fun h => hjI (h ▸ hl)) (fun h => hkI (h ▸ hl)),
        piecewise_eq_of_mem _ _ _ hl,piecewise_eq_of_mem _ _ _ hl]
    have hn : τ l ∉ I := by
      intro h
      apply hl
      exact (τ.injective (ht _ (fun e => hjI (e ▸ h)) (fun e => hkI (e ▸ h)))) ▸ h
    rw [piecewise_eq_of_notMem _ _ _ hn,piecewise_eq_of_notMem _ _ _ hl]
    rfl)

end AlgebraicLifting.GTheorem.McMullen
