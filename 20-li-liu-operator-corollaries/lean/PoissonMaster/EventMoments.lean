import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace PoissonMaster.EventMoments
noncomputable section

abbrev Row := List ℤ
abbrev Gram := List Row
abbrev Moments := ℕ → ℝ

def ev (ns : List ℕ) (r : Row) (m : Moments) : ℝ :=
  ((ns.zip r).map fun (n,z) => (z : ℝ)*m n).sum

def origin (ns : List ℕ) (m : Moments) :=
  (ns.map fun i => if i == 0 then m i else 0).sum

def residual (ns : List ℕ) (a b u : Row) (d : ℤ) : ℕ :=
  ((ns.zip (a.zip (b.zip u))).map fun (n,x,y,z) =>
    (y-x+2*z-(if n == 0 then d else 0)).natAbs).sum

def unknown (ns : List ℕ) (high : ℕ → Bool) (a b u : Row) : ℕ :=
  ((ns.zip (a.zip (b.zip u))).map fun (n,x,y,z) =>
    if high n then (x-y+z).natAbs else 0).sum

theorem length_fold (xs : List Row) (r : Row) (n : ℕ)
    (hr : r.length = n) (h : ∀ u ∈ xs, u.length = n) :
    (xs.foldl (List.zipWith (·+·)) r).length = n := by
  induction xs generalizing r with
  | nil => exact hr
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [List.length_zipWith,hr,h x (by simp),min_self]
    · exact fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem pay (c : ℤ) (m C : ℝ) (hm : |m| ≤ C) :
    (c:ℝ)*m ≤ C*(c.natAbs:ℝ) := by
  have h : (c.natAbs:ℝ) = |(c:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h]
  exact (le_abs_self _).trans (by
    rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _))

theorem move (ns : List ℕ) (a b u : Row) (d : ℤ) (m : Moments) (C : ℝ)
    (ha : a.length = ns.length) (hb : b.length = ns.length) (hu : u.length = ns.length)
    (hm : ∀ n ∈ ns, |m n| ≤ C) :
    ev ns b m - ev ns a m + 2*ev ns u m - d*origin ns m ≤ C*(residual ns a b u d : ℝ) := by
  induction ns generalizing a b u with
  | nil => simp [ev,origin,residual]
  | cons n ns ih =>
    cases a <;> cases b <;> cases u <;> simp only [List.length_nil,List.length_cons,
      Nat.succ.injEq, Nat.zero_ne_add_one] at ha hb hu
    rename_i x a y b z u
    have h := ih a b u ha hb hu (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    have q := pay (y-x+2*z-(if n == 0 then d else 0)) _ C (hm n (by simp))
    simp only [ev,origin,residual,List.zip_cons_cons,List.map_cons,List.sum_cons,
      Nat.cast_add] at h ⊢
    split <;> rename_i e <;> simp only [e,↓reduceIte] at q ⊢ <;>
      push_cast at q <;> linarith only [h,q]

theorem project (ns : List ℕ) (high : ℕ → Bool) (a b u : Row) (m : Moments) (C : ℝ)
    (ha : a.length = ns.length) (hb : b.length = ns.length) (hu : u.length = ns.length)
    (hm : ∀ n ∈ ns, |m n| ≤ C) (hz : ∀ n ∈ ns, high n = false → m n = 0) :
    ev ns a m - ev ns b m + ev ns u m ≤ C*(unknown ns high a b u : ℝ) := by
  induction ns generalizing a b u with
  | nil => simp [ev,unknown]
  | cons n ns ih =>
    cases a <;> cases b <;> cases u <;> simp only [List.length_nil,List.length_cons,
      Nat.succ.injEq, Nat.zero_ne_add_one] at ha hb hu
    rename_i x a y b z u
    have h := ih a b u ha hb hu (fun i hi => hm i (List.mem_cons_of_mem _ hi))
      (fun i hi => hz i (List.mem_cons_of_mem _ hi))
    have q := pay (x-y+z) _ C (hm n (by simp))
    simp only [ev,unknown,List.zip_cons_cons,List.map_cons,List.sum_cons,Nat.cast_add] at h ⊢
    push_cast at q
    cases e : high n
    · simp only [hz n (by simp) e, Bool.false_eq_true,↓reduceIte,Nat.cast_zero]
      linarith only [h]
    · simp only [↓reduceIte]
      linarith only [h,q]

theorem ev_add (ns : List ℕ) (u : Row) (m w : Moments) :
    ev ns u (fun i => m i + w i) = ev ns u m + ev ns u w := by
  simp only [ev,mul_add,List.sum_map_add]

theorem ev_sub (ns : List ℕ) (u : Row) (m w : Moments) :
    ev ns u (fun i => m i - w i) = ev ns u m - ev ns u w := by
  unfold ev
  induction ns.zip u with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- m is the unsigned functional and w the signed one. P,Q are the
two good-state functionals. The other two are determined by subtraction.
PSD is imposed only on squares, with the same coordinates for all states. -/
structure Four (ns : List ℕ) (high : ℕ → Bool) (C : ℝ)
    (width : ℕ) (coeff : Gram → Row) (avg : Gram → ℝ) (m w P Q : Moments) : Prop where
  gauss : ∀ A, (∀ r ∈ A, r.length = width) → ev ns (coeff A) m = avg A
  low : ∀ n ∈ ns, high n = false → w n = 0
  signed : ∀ n ∈ ns, |w n| ≤ C
  plus : ∀ n ∈ ns, |P n| ≤ C
  minus : ∀ n ∈ ns, |Q n| ≤ C
  goodP : ∀ A, (∀ r ∈ A, r.length = width) → 0 ≤ ev ns (coeff A) P
  goodQ : ∀ A, (∀ r ∈ A, r.length = width) → 0 ≤ ev ns (coeff A) Q
  badP : ∀ A, (∀ r ∈ A, r.length = width) → 2 * ev ns (coeff A) P ≤ ev ns (coeff A) (fun i => m i + w i)
  badQ : ∀ A, (∀ r ∈ A, r.length = width) → 2 * ev ns (coeff A) Q ≤ ev ns (coeff A) (fun i => m i - w i)

structure Two (ns : List ℕ) (C : ℝ)
    (width : ℕ) (coeff : Gram → Row) (avg : Gram → ℝ) (m P : Moments) : Prop where
  gauss : ∀ A, (∀ r ∈ A, r.length = width) → ev ns (coeff A) m = avg A
  cap : ∀ n ∈ ns, |P n| ≤ C
  good : ∀ A, (∀ r ∈ A, r.length = width) → 0 ≤ ev ns (coeff A) P
  bad : ∀ A, (∀ r ∈ A, r.length = width) → ev ns (coeff A) P ≤ ev ns (coeff A) m

variable {ns : List ℕ} {high : ℕ → Bool} {C : ℝ}
    {width : ℕ} {coeff : Gram → Row} {avg : Gram → ℝ} {m w P Q : Moments}

theorem four_bound (H : Four ns high C width coeff avg m w P Q) (A B F J : Gram)
    (wb : ∀ r ∈ B, r.length = width) (hjw : ∀ r ∈ J, r.length = width)
    (wa : ∀ r ∈ A, r.length = width) (wf : ∀ r ∈ F, r.length = width)
    (u : Row) (d : ℤ) (hu : u.length = ns.length)
    (ha : (coeff A).length = ns.length) (hb : (coeff B).length = ns.length)
    (hf : (coeff F).length = ns.length) (hj : (coeff J).length = ns.length) :
    2*ev ns u P + 2*ev ns u Q + ev ns u w/2 ≤
    (avg A+avg B)/2 + (d:ℝ)*(origin ns P+origin ns Q) +
    C/2*((2*(residual ns (coeff A) (coeff F) u d +
      residual ns (coeff B) (coeff J) u d) + unknown ns high (coeff A) (coeff B) u : ℕ):ℝ) := by
  have x := H.badP A wa
  have y := H.badQ B wb
  rw [ev_add,H.gauss A wa] at x
  rw [ev_sub,H.gauss B wb] at y
  push_cast
  linarith only [x,y,H.goodP F wf,H.goodQ J hjw,
    move _ _ _ _ d _ _ ha hf hu H.plus,move _ _ _ _ d _ _ hb hj hu H.minus,
    project _ _ _ _ _ _ _ ha hb hu H.signed H.low]

theorem two_bound (H : Two ns C width coeff avg m P) (A F : Gram)
    (wa : ∀ r ∈ A, r.length = width) (wf : ∀ r ∈ F, r.length = width)
    (u : Row) (d : ℤ) (hu : u.length = ns.length)
    (ha : (coeff A).length = ns.length) (hf : (coeff F).length = ns.length) :
    2*ev ns u P ≤ avg A + (d:ℝ)*origin ns P +
    C/2*((2*residual ns (coeff A) (coeff F) u d : ℕ):ℝ) := by
  have x := H.bad A wa
  rw [H.gauss A wa] at x
  push_cast
  linarith only [x,H.good F wf,move _ _ _ _ d _ _ ha hf hu H.cap]

end
end PoissonMaster.EventMoments
