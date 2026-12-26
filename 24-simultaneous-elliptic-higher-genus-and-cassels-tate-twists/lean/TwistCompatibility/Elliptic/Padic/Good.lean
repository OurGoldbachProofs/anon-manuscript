import TwistCompatibility.Elliptic.Padic.Residues

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

variable {h k x y : ℚ_[p]} {a b c : Class}

theorem nonzero_norm {x : ℚ_[p]} (e : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [e]; exact one_ne_zero)

theorem ne_norm (e : ‖x‖ < ‖y‖) : x ≠ y := fun he => e.ne (congrArg (‖·‖) he)

theorem norm_sub_le (x y : ℚ_[p]) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using Padic.nonarchimedean x (-y)

theorem norm_dom (e : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  apply le_antisymm ((norm_sub_le x y).trans (max_le le_rfl e.le))
  have ha := Padic.nonarchimedean (x-y) y
  rw [sub_add_cancel] at ha
  exact (le_max_iff.mp ha).resolve_right e.not_ge

theorem last_eq (ht : a+b+c = 0) : c = a+b := by
  exact add_left_cancel (ht.trans (twice (a+b)).symm)

theorem first_eq (ht : a+b+c = 0) : a = b+c :=
  last_eq (by rwa [add_comm (b+c),← add_assoc])

theorem second_eq (ht : a+b+c = 0) : b = a+c := last_eq (by rwa [add_right_comm])

theorem outside (hp : p ≠ 2) (hh : ‖h‖ < ‖x‖) (hk : ‖k‖ < ‖x‖) (m : At h k x a b c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨ht,u,v,w⟩ := m
  have ha := u (norm_pos_iff.mp ((norm_nonneg h).trans_lt hh))
  have hb := (v (ne_norm hh).symm).trans (dominates hp hh)
  have hc := (w (ne_norm hk).symm).trans (dominates hp hk)
  rw [ha,hb,hc,twice,zero_add] at ht
  exact ⟨ha.trans ht,hb.trans ht,hc.trans ht⟩

theorem shift_at (m : At h k x a b c) : At (-h) (k-h) (x-h) b a c := by
  refine ⟨by rw [add_comm b a]; exact m.1,fun hn => m.2.2.1 (sub_ne_zero.mp hn),?_,?_⟩
  · intro hn
    rw [sub_neg_eq_add,sub_add_cancel]
    exact m.2.1 (fun e => hn (by rw [e,zero_sub]))
  · intro hn
    rw [sub_sub_sub_cancel_right]
    exact m.2.2.2 (fun e => hn (by rw [e]))

theorem good_first (hp : p ≠ 2) (hh : ‖h‖ = 1) (hk : ‖k‖ = 1) (m : At h k x a b c) :
    a.1 = 0 := by
  rcases lt_trichotomy ‖x‖ 1 with hx|hx|hx
  · have hu := hx.trans_eq hh.symm
    have hv := hx.trans_eq hk.symm
    rw [first_eq m.1,m.2.2.1 (ne_norm hu),m.2.2.2 (ne_norm hv),small_left hp hu,small_left hp hv]
    simp [parity_zero (show ‖-h‖ = 1 by rwa [norm_neg]),parity_zero (show ‖-k‖ = 1 by rwa [norm_neg])]
  · rw [m.2.1 (nonzero_norm hx),parity_zero hx]
  · rw [(outside hp (hh.trans_lt hx) (hk.trans_lt hx) m).1]
    rfl

structure Good (h k : ℚ_[p]) : Prop where
  left : ‖h‖ = 1
  right : ‖k‖ = 1
  diff : ‖h-k‖ = 1

theorem Good.distinct (s : Good h k) : Distinct h k :=
  ⟨nonzero_norm s.left,nonzero_norm s.right,sub_ne_zero.mp (nonzero_norm s.diff)⟩

theorem good_upper (hp : p ≠ 2) (s : Good h k) (m : Hit h k a b c) :
    a.1 = 0 ∧ b.1 = 0 ∧ c.1 = 0 := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,m⟩
  · exact ⟨rfl,rfl,rfl⟩
  have ha := good_first hp s.left s.right m
  have hb := good_first hp (by rw [norm_neg,s.left]) (by rw [norm_sub_rev,s.diff]) (shift_at m)
  exact ⟨ha,hb,by rw [last_eq m.1,Prod.fst_add,ha,hb,zero_add]⟩
theorem good_lines (hp : p ≠ 2) (s : Good h k) :
    Hit h k (0,1) 0 (0,1) ∧ Hit h k 0 (0,1) (0,1) ∧ Hit h k (0,1) (0,1) 0 := by
  let e : Class := (0,1)
  obtain ⟨b,c,t⟩ := projection hp s.left.le s.right.le s.diff
  obtain ⟨a',c',t'⟩ := projection hp (h := -h) (k := k-h) (by rw [norm_neg,s.left])
    (by rw [norm_sub_rev,s.diff]) (by rw [show -h-(k-h) = -k by ring,norm_neg,s.right])
  obtain ⟨a'',b'',t''⟩ := projection hp (h := -k) (k := h-k) (by rw [norm_neg,s.right])
    s.diff.le (by rw [show -k-(h-k) = -h by ring,norm_neg,s.left])
  have u := shift_hit t'
  have v := swap_hit (shift_hit t'')
  have dich (a : Class) (ha : a.1 = 0) : a = 0 ∨ a = e := by
    obtain ⟨i,j⟩ := a
    change i = 0 at ha
    subst i
    unfold e
    revert j
    decide +kernel
  have l : Hit h k e 0 e ∨ Hit h k e e 0 := by
    rw [last_eq (trace_zero t)] at t
    rcases dich b (good_upper hp s t).2.1 with rfl|rfl
    · rw [add_zero] at t
      exact Or.inl t
    · rw [twice] at t
      exact Or.inr t
  have r : Hit h k 0 e e ∨ Hit h k e e 0 := by
    rw [last_eq (trace_zero u)] at u
    rcases dich a' (good_upper hp s u).1 with rfl|rfl
    · rw [zero_add] at u
      exact Or.inl u
    · rw [twice] at u
      exact Or.inr u
  have d : Hit h k 0 e e ∨ Hit h k e 0 e := by
    rw [second_eq (trace_zero v)] at v
    rcases dich a'' (good_upper hp s v).1 with rfl|rfl
    · rw [zero_add] at v
      exact Or.inl v
    · rw [twice] at v
      exact Or.inr v
  have lr (x : Hit h k e 0 e) (y : Hit h k 0 e e) : Hit h k e e 0 := by
    simpa only [zero_add,add_zero,twice] using add_hit hp s.distinct x y
  have ld (x : Hit h k e 0 e) (z : Hit h k e e 0) : Hit h k 0 e e := by
    simpa only [zero_add,add_zero,twice] using add_hit hp s.distinct x z
  have rd (y : Hit h k 0 e e) (z : Hit h k e e 0) : Hit h k e 0 e := by
    simpa only [zero_add,add_zero,twice] using add_hit hp s.distinct y z
  change Hit h k e 0 e ∧ Hit h k 0 e e ∧ Hit h k e e 0
  rcases l with l|l
  · rcases r with r|r
    · exact ⟨l,r,lr l r⟩
    · exact ⟨l,ld l r,r⟩
  rcases d with d|d
  · exact ⟨rd d l,d,l⟩
  exact ⟨d,ld d l,l⟩

theorem good_image (hp : p ≠ 2) (s : Good h k) :
    (a,b,c) ∈ Set.range (kummerMap h k) ↔ a+b+c = 0 ∧ a.1 = 0 ∧ b.1 = 0 ∧ c.1 = 0 := by
  rw [range_iff hp s.distinct]
  refine ⟨fun t => ⟨trace_zero t,good_upper hp s t⟩,?_⟩
  rintro ⟨ht,ha,hb,_⟩
  rw [last_eq ht]
  obtain ⟨i,j⟩ := a
  obtain ⟨u,v⟩ := b
  change i = 0 at ha
  change u = 0 at hb
  subst i u
  obtain ⟨l,r,d⟩ := good_lines hp s
  fin_cases j <;> fin_cases v <;>
    first | exact zero_hit _ _ | exact l | exact r | exact d

end TwistCompatibility.Elliptic.Odd
