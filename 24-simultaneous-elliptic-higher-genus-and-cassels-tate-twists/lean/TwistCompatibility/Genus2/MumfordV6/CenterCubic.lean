import TwistCompatibility.Genus2.MumfordV6.Center
import TwistCompatibility.Genus2.MumfordV6.CubicCharts
import TwistCompatibility.Genus2.MumfordV6.PairDiskWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
open scoped Classical
local notation "F" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]}

variable {R : ℝ} {x : ℚ_[p]} {a b c : SC}

theorem compare_outer (hp : p ≠ 2) {j : Fin 5} (h : ‖r 0-r j‖ < ‖x-r 0‖) :
    cl (x-r j) = cl (x-r 0) := by
  have he := dominates hp (x := x-r 0) (y := r j-r 0) (by rwa [norm_sub_rev])
  rwa [sub_sub_sub_cancel_right] at he

theorem outer_mem (hp : p ≠ 2) (hn : ‖r 0-r 1‖ < R)
    (hs : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r j‖ = R)
    (ha : x ≠ r 2 → a = cl d + cl (x-r 2))
    (hb : x ≠ r 3 → b = cl d + cl (x-r 3))
    (hc : x ≠ r 4 → c = cl d + cl (x-r 4)) (ht : a+b+c = 0) :
    (a,b) ∈ insert (far r d 2,far r d 3)
      (LinearMap.range (forget (r := r) (d := d)) : Set (SC × SC)) := by
  rcases lt_trichotomy ‖x-r 0‖ R with hl|he|hg
  · have hv (j : Fin 5) (hj : 2 ≤ j.val) :
        x ≠ r j ∧ cl (x-r j) = cl (r 0-r j) := by
      have h : ‖r 0-x‖ < ‖r 0-r j‖ := by rw [norm_sub_rev (r 0) x,hs j hj]; exact hl
      have eq := dominates hp h
      rw [show r 0-r j-(r 0-x) = x-r j by ring] at eq
      exact ⟨fun e => h.ne (by rw [e]),eq⟩
    apply Set.mem_insert_iff.mpr
    left
    rw [ha (hv 2 (by decide)).1,hb (hv 3 (by decide)).1,(hv 2 (by decide)).2,(hv 3 (by decide)).2]
    rfl
  · let u := cl d + cl (x-r 0)
    have hu : back r d = 0 → u.1 = 0 := by
      intro hm
      have hv : u.1 = (far r d 2).1 :=
        congrArg ((cl d).1 + ·) (parity_same (he.trans (hs 2 (by decide)).symm))
      rw [hv,← at_center hs 2 (by decide),hm]
      rfl
    let z : Five := ![u,u,a,b,c]
    have hf : Factors r d x z := by
      constructor
      · simp [z,Fin.sum_univ_succ,← add_assoc,twice,ht]
      intro i hi
      fin_cases i
      · rfl
      · exact congrArg (cl d + ·) (compare_outer hp (hn.trans_eq he.symm)).symm
      · exact ha hi
      · exact hb hi
      exact hc hi
    have hv : z ∈ image r d :=
      Submodule.subset_span ((rows_iff hp).mpr ⟨x,hf⟩)
    exact Set.mem_insert_of_mem _ ⟨⟨z,hv,rfl,hu⟩,rfl⟩
  have hv (j : Fin 5) (hj : 2 ≤ j.val) :
      x ≠ r j ∧ cl (x-r j) = cl (x-r 0) := by
    have h : ‖r 0-r j‖ < ‖x-r 0‖ := (hs j hj).trans_lt hg
    exact ⟨fun e => h.ne (by rw [e,norm_sub_rev]), compare_outer hp h⟩
  rw [ha (hv 2 (by decide)).1,hb (hv 3 (by decide)).1,hc (hv 4 (by decide)).1,
    (hv 2 (by decide)).2,(hv 3 (by decide)).2,(hv 4 (by decide)).2,twice,zero_add] at ht
  rw [ha (hv 2 (by decide)).1,hb (hv 3 (by decide)).1,(hv 2 (by decide)).2,(hv 3 (by decide)).2,ht]
  exact Set.mem_insert_of_mem _ (Submodule.zero_mem _)

theorem spread (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hn : ‖r 0-r 1‖ < R) (hs : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r j‖ = R) :
    3 ≤ ((LinearMap.range (forget (r := r) (d := d))) : Set (SC × SC)).ncard := by
  have hd' : Elliptic.Odd.Distinct (d*(r 3-r 2)) (d*(r 4-r 2)) :=
    ⟨mul_ne_zero hd (sub_ne_zero.mpr (hr.ne (by decide))),
      mul_ne_zero hd (sub_ne_zero.mpr (hr.ne (by decide))),
      fun e => hr.ne (by decide : (3:Fin 5) ≠ 4) (sub_left_inj.mp (mul_left_cancel₀ hd e))⟩
  let F' := (LinearMap.range (forget (r := r) (d := d)) : Set (SC × SC))
  suffices 4 ≤ (insert (far r d 2,far r d 3) F').ncard by
    have h := this.trans (Set.ncard_insert_le _ _)
    exact Nat.le_of_succ_le_succ h
  refine (cubic_four hp hd').trans (Set.ncard_le_ncard ?_)
  intro w hw
  by_cases h : w = 0
  · exact h.symm ▸ Set.mem_insert_of_mem _ (Submodule.zero_mem _)
  obtain ⟨u,ha,hb,hc⟩ := SplitTriple.affine hd hw h
  have shift (z : ℚ_[p]) : u+r 2-z = u-(z-r 2) := by ring
  apply outer_mem hp hn hs (x := u+r 2) (c := w.1+w.2)
  · rw [← sub_ne_zero,add_sub_cancel_right]
    exact ha
  · rw [← sub_ne_zero,shift,sub_ne_zero]
    exact hb
  · rw [← sub_ne_zero,shift,sub_ne_zero]
    exact hc
  exact twice _

theorem one (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (h : One r) :
    4 ≤ finrank F (image r d) := by
  obtain ⟨R,hn,hs⟩ := h
  have hm (j : Fin 5) (hj : 2 ≤ j.val) : ‖r 0-r j‖ = R := hs 0 j (by omega) hj
  have hg (j : Fin 5) (hj : 2 ≤ j.val) : ‖r 0-r 1‖ < ‖r 0-r j‖ :=
    hn.trans_eq (hm j hj).symm
  refine one_rank (pair_unit hp hr hd hg) ?_ (spread hp hr hd hn hm)
  refine lt_of_le_of_ne inf_le_left fun he => ?_
  by_cases hb : back r d = 0
  · obtain ⟨b,hb',hv⟩ := pair_odd hp hr hd hg hb 2 (by decide)
      (fun i hi => by rw [hm 2 (by decide),hm i hi])
    rw [← he] at hv
    have hz : b.1 = 0 := hv.2.2 hb
    rw [← at_center hm 2 (by decide),hb,hz] at hb'
    exact (by decide : (0 : F) ≠ 1+0) hb'
  obtain ⟨a,b,hab,hv⟩ := pair_root hp hr hd hg
  rw [← he] at hv
  exact hb (hab.symm.trans (CharTwo.add_eq_zero.mpr (show a = b from hv.2.1)))

end TwistCompatibility.Genus2.MumfordV6.Tree
