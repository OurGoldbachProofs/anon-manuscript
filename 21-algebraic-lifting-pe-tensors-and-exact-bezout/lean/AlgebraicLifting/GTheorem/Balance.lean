import AlgebraicLifting.GTheorem.FaceShift

/-! McMullen's restriction argument. A kernel vector gives a primitive
class on each incident facet. The weighted sum of their signed norms
vanishes. -/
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

theorem ZeroOn.signed_zero (e : Frame I J H R) (hz : ZeroOn p A I J H a x) (b : Idx d → Idx d) :
    signed p A I J H a x b = 0 := by
  rw [signed,sum_eq_zero,mul_zero]
  intro t _
  apply mul_eq_zero_of_right
  apply hz
  · intro k hk
    rw [piecewise_eq_of_mem _ _ _ hk]
    rfl
  intro k hk
  rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.mp e.jh hk),piecewise_eq_of_mem _ _ _ hk]

theorem signed_expand (e : Frame I J H R) (hj : j ∈ H) (p : ChamberPolar B.D)
    (A : T → Tuple d (Index s)) (a : Word d (Index s)) (x : T → ℝ)
    (b : Idx d → Idx d) (z : V d) :
    signed p A I J H a x b = ∑ i, (B.h i - B.D.L i z) *
      signed p A I (insert j J) (H.erase j) (update a j i) x b := by
  have hjI := disjoint_right.mp e.ih hj
  have hjJ := disjoint_right.mp e.jh hj
  let W (t : T) := J.piecewise (atoms a) (H.piecewise (fun _ => B.h) (fun i => A t (b i)))
  have hw (t : T) : update (W t) j B.h = W t := by
    have he : W t j = B.h := by
      unfold W
      rw [piecewise_eq_of_notMem _ _ _ hjJ,piecewise_eq_of_mem _ _ _ hj]
    exact he ▸ update_eq_self j (W t)
  have he (t : T) (i : Row s) :
      (insert j J).piecewise (atoms (update a j i))
        ((H.erase j).piecewise (fun _ => B.h) (fun k => A t (b k))) =
        update (W t) j (atom i) := by
    funext k
    by_cases hk : k = j <;> simp [hk,piecewise,W,atoms]
  unfold signed
  simp only [he,mul_sum]
  rw [sum_comm (s := (univ : Finset (Row s)))]
  refine sum_congr rfl fun t _ => ?_
  have h := expand p A x hjI (W t) B.h z
  rw [hw] at h
  change _ * (_ * input _ _ _ _ (W t)) = _
  rw [h,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem support_detect (f : FreeFace B J a) (hjI : j ∉ I) (hjJ : j ∉ J)
    (h : ∀ i ∉ J.image a, ZeroOn p A I (insert j J) ∅ (update a j i) x) :
    ZeroOn p A I J ∅ a x := by
  intro W hw _
  obtain ⟨z,hz⟩ := f.normalize (W j)
  have he := expand p A x hjI W (W j) z
  rw [update_eq_self] at he
  rw [he]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ J.image a
  · rw [hz _ hi,sub_self,zero_mul]
  apply mul_eq_zero_of_right
  refine h i hi _ ?_ (by simp)
  intro k hk
  rcases mem_insert.mp hk with rfl|hk'
  · rw [update_self,update_self]
  have hn : k ≠ j := fun e => hjJ (e ▸ hk')
  rw [update_of_ne hn,hw _ hk',update_of_ne hn]

theorem hard_lefschetz_step {m : ℕ} (hr : ∀ l, l + 1 = m → HR p l) : HL p m := by
  intro T _ A I J H R a e hm f x hx
  by_cases he : H = ∅
  · exact he ▸ hx
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨b,hb⟩ := e.copy
  obtain ⟨z,hz⟩ := f.center
  let term (i : Row s) := (B.h i - B.D.L i z) *
    signed p A I (insert j J) (H.erase j) (update a j i) x b
  have eq : ∑ i, term i = 0 :=
    (signed_expand e hj p A a x b z).symm.trans (hx.signed_zero e b)
  have pos (i : Row s) (hi : i ∉ J.image a)
      (h : ¬ ZeroOn p A I (insert j J) ∅ (update a j i) x) : 0 < term i := by
    have hf := free_of_nonzero h (e.move hj).ij
      (update_inj f.1 (disjoint_right.mp e.jh hj) hi)
    have hd : 2*I.card+(H.erase j).card+1 = m := by
      rw [card_erase_of_mem hj]
      have := card_pos.mpr (show H.Nonempty from ⟨j,hj⟩)
      omega
    exact mul_pos ((hz i).2.mpr hi)
      (hr _ hd A (e.move hj) rfl hf _ (hx.child e hj i) h b hb)
  have nonneg (i : Row s) (_ : i ∈ univ) : 0 ≤ term i := by
    by_cases hi : i ∈ J.image a
    · have hz' := le_antisymm (not_lt.mp (mt (hz i).2.mp (not_not.mpr hi))) (hz i).1
      unfold term
      rw [hz',zero_mul]
    by_cases ht : ZeroOn p A I (insert j J) ∅ (update a j i) x
    · have hv : ZeroOn p A I (insert j J) (H.erase j) (update a j i) x :=
        fun W hw _ => ht W hw (by simp)
      unfold term
      rw [hv.signed_zero (e.move hj),mul_zero]
    exact (pos i hi ht).le
  apply support_detect f (disjoint_right.mp e.ih hj) (disjoint_right.mp e.jh hj)
  intro i hi
  by_contra h
  exact (pos i hi h).ne' ((sum_eq_zero_iff_of_nonneg nonneg).mp eq i (mem_univ _))

theorem by_dimension (p : ChamberPolar B.D)
    (signature_step : ∀ m ≤ d, HL p m → HR p m)
    (m : ℕ) (hm : m ≤ d) : HL p m ∧ HR p m := by
  induction m with
  | zero =>
    have hl : HL p 0 := hard_lefschetz_step (by intro l e; omega)
    exact ⟨hl,signature_step _ hm hl⟩
  | succ m ih =>
    have hl : HL p (m+1) := hard_lefschetz_step fun _ e => (Nat.succ.inj e).symm ▸ (ih (by omega)).2
    exact ⟨hl,signature_step _ hm hl⟩

end AlgebraicLifting.GTheorem.McMullen
