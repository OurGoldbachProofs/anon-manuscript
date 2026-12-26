import TwistCompatibility.Genus2.MumfordV6.Cubic

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree.SplitTriple
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "SC" => Elliptic.Odd.Class

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x h k : ℚ_[p]} {w : SC × SC}

def chart (d h k x : ℚ_[p]) (w : SC × SC) : Prop :=
  (x ≠ 0 → w.1 = cl d + cl x) ∧
  (x ≠ h → w.2 = cl d + cl (x-h)) ∧
  (x ≠ k → w.1 + w.2 = cl d + cl (x-k))

theorem affine (hd : d ≠ 0) (hm : w ∈ cubic (d*h) (d*k)) (hw : w ≠ 0) :
    ∃ x, chart d h k x w := by
  rcases hm with ⟨u,v,_⟩|⟨z,_,ha,hb,hc⟩
  · exact (hw (Prod.ext u v)).elim
  let x := z/d
  have he : z = d*x := by rw [show x = z/d by rfl,mul_div_cancel₀ _ hd]
  rw [he] at ha hb hc
  refine ⟨x,?_ ,?_,?_⟩
  · exact fun hx => (ha (mul_ne_zero hd hx)).trans (cl_mul hd hx)
  · intro hx
    rw [hb (mt (mul_left_cancel₀ hd) hx),← mul_sub,cl_mul hd (sub_ne_zero.mpr hx)]
  intro hx
  rw [hc (mt (mul_left_cancel₀ hd) hx),← mul_sub,cl_mul hd (sub_ne_zero.mpr hx)]

theorem chart_outer (hp : p ≠ 2) (t : chart d h k x w) (hh : ‖h‖ < ‖x‖)
    (hk : ‖k‖ < ‖x‖) : w = 0 := by
  have h0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hh)
  obtain ⟨u,v,s⟩ := t
  have ha := u h0
  have hb := v (ne_norm hh).symm
  have hc := s (ne_norm hk).symm
  rw [dominates hp hh,← ha] at hb
  rw [dominates hp hk,← ha,hb,twice] at hc
  exact Prod.ext hc.symm (hb.trans hc.symm)

theorem chart_inner (hp : p ≠ 2) (t : chart d h k x w) (hh : ‖x‖ < ‖h‖)
    (hk : ‖x‖ < ‖k‖) :
    w = ((cl d + cl (-h)) + (cl d + cl (-k)),cl d + cl (-h)) := by
  have hb := t.2.1 (ne_norm hh)
  have hc := t.2.2 (ne_norm hk)
  rw [small_left hp hh] at hb
  rw [small_left hp hk] at hc
  exact Prod.ext (by rw [← hb,← hc,add_left_comm,twice,add_zero]) hb

def separated (r : Fin 5 → ℚ_[p]) : Prop :=
  ∀ i : Fin 5, i.val < 3 → ∀ j : Fin 5, 3 ≤ j.val → ‖r i-r 0‖ < ‖r 0-r j‖

def interior (r : Fin 5 → ℚ_[p]) (x : ℚ_[p]) : Prop :=
  ∀ j : Fin 5, 3 ≤ j.val → ‖x‖ < ‖r 0-r j‖

theorem far (hs : separated r) (hx : ¬interior r x) (i : Fin 5) (hi : i.val < 3) :
    ‖r i-r 0‖ < ‖x‖ := by
  by_contra he
  exact hx (fun j hj => (not_lt.mp he).trans_lt (hs i hi j hj))

def entry (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (i : Fin 5) := cl d + cl (r 0-r i)
def lead (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) := d * ((r 0-r 3) * (r 0-r 4))

theorem lead_ne (hr : Function.Injective r) (hd : d ≠ 0) : lead r d ≠ 0 :=
  mul_ne_zero hd (mul_ne_zero (sub_ne_zero.mpr (hr.ne (by decide)))
    (sub_ne_zero.mpr (hr.ne (by decide))))

theorem lead_class (hr : Function.Injective r) (hd : d ≠ 0) :
    cl (lead r d) = cl d + (entry r d 3 + entry r d 4) := by
  have he := right_ne_zero_of_mul (lead_ne hr hd)
  rw [lead,cl_mul hd he,cl_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),entry,
    entry,add_add_add_comm (cl d),twice,zero_add]

def innerRow (a b : SC) (w : SC × SC) : Five :=
  ![w.1 + (a+b),w.2 + (a+b),w.1+w.2+(a+b),a,b]

def outerRow (w : SC × SC) : Five := ![w.1,w.1,w.1,w.2,w.1+w.2]

theorem inner_trace (a b : SC) (w : SC × SC) : ∑ i, innerRow a b w i = 0 := by
  simp [innerRow,Fin.sum_univ_succ]
  rw [add_assoc (w.1+w.2),twice,add_zero,← add_assoc,add_add_add_comm w.1,twice (a+b),add_zero,twice]

theorem outer_trace (w : SC × SC) : ∑ i, outerRow w i = 0 := by
  simp [outerRow,Fin.sum_univ_succ]
  rw [← add_assoc w.1 w.1,twice,zero_add,← add_assoc,twice]

theorem inside (hp : p ≠ 2) (hs : separated r) (hw : w ≠ 0)
    (t : chart d (r 1-r 0) (r 2-r 0) x w) : interior r x := by
  by_contra he
  exact hw (chart_outer hp t (far hs he 1 (by decide)) (far hs he 2 (by decide)))

theorem outside (hp : p ≠ 2) (hw : w ≠ (entry r d 3 + entry r d 4,entry r d 3))
    (t : chart d (r 3-r 0) (r 4-r 0) x w) : ¬ interior r x := by
  intro he
  apply hw
  have h := chart_inner hp t (by rw [norm_sub_rev]; exact he 3 (by decide))
    (by rw [norm_sub_rev]; exact he 4 (by decide))
  rwa [neg_sub,neg_sub] at h

end TwistCompatibility.Genus2.MumfordV6.Tree.SplitTriple
