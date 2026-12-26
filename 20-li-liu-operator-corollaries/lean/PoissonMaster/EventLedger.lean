import PoissonMaster.EventMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace PoissonMaster.EventMoments
noncomputable section

/-- All four functionals are measured in units of one integer coefficient.
W is zero and Q unused in the symplectic case. -/
structure Law where
  M : Moments
  W : Moments
  P : Moments
  Q : Moments

structure Table where
  labels : List ℕ
  high : ℕ → Bool
  C : ℚ
  scale : ℤ
  width : ℕ
  coeff : Gram → Row
  avg : Gram → ℚ
  center : Row
  delta : ℤ
  entry : ℚ
  energy : ℚ

namespace Table
variable (T : Table)

def hypothesis (k : ℚ) (L : Law) (q : ℝ) : Prop :=
  if k = 2 then
    Four T.labels T.high T.C T.width T.coeff (fun a => (T.avg a:ℝ)) L.M L.W L.P L.Q ∧
    T.scale * (origin T.labels L.P + origin T.labels L.Q) = q
  else
    Two T.labels T.C T.width T.coeff (fun a => (T.avg a:ℝ)) L.M L.P ∧
    T.scale * origin T.labels L.P = q

def gain (k : ℚ) (L : Law) : ℝ :=
  if k = 2 then 2*ev T.labels T.center L.P + 2*ev T.labels T.center L.Q +
    ev T.labels T.center L.W/2
  else 2*ev T.labels T.center L.P

def mean (k : ℚ) (gs : List Gram) : ℚ :=
  let bad := gs.take (if k = 2 then 2 else 1)
  (bad.map T.avg).sum / (bad.length:ℚ)

def units (gs : List Gram) : ℕ :=
  match gs.map T.coeff with
  | [a,b,c,e] => 2*(residual T.labels a c T.center T.delta +
        residual T.labels b e T.center T.delta)+unknown T.labels T.high a b T.center
  | [a,c] => 2*residual T.labels a c T.center T.delta
  | _ => 0

theorem two_shape {α : Type} (s : List α) (h : s.length = 2) :
    ∃ a b, s = [a,b] := by
  match s with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

theorem four_shape {α : Type} (s : List α) (h : s.length = 4) :
    ∃ a b c d, s = [a,b,c,d] := by
  match s with
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

theorem comparison (k : ℚ) (gs : List Gram) (L : Law) (q : ℝ)
    (hs : T.hypothesis k L q) (hn : gs.length = if k = 2 then 4 else 2)
    (hw : ∀ g ∈ gs, ∀ r ∈ g, r.length = T.width)
    (hu : T.center.length = T.labels.length)
    (ha : ∀ g ∈ gs, (T.coeff g).length = T.labels.length) :
    T.gain k L ≤ (T.mean k gs:ℝ) + T.delta*(q/T.scale) +
      (T.C:ℝ)/2*(T.units gs:ℝ) ∨ T.scale = 0 := by
  by_cases h : T.scale = 0
  · exact .inr h
  left
  have h0 : (T.scale:ℝ) ≠ 0 := by exact_mod_cast h
  unfold hypothesis at hs
  unfold gain mean units
  by_cases hk : k = 2
  · simp only [hk,↓reduceIte] at hs hn ⊢
    obtain ⟨a,b,c,e,rfl⟩ := four_shape gs hn
    have l := four_bound hs.1 a b c e
      (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) T.center T.delta hu
      (ha _ (by simp)) (ha _ (by simp)) (ha _ (by simp)) (ha _ (by simp))
    rw [← hs.2,mul_div_cancel_left₀ _ h0]
    simpa only [List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,List.length_cons,List.length_nil,Rat.cast_div,Rat.cast_add,
      Rat.cast_natCast,Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,zero_add,one_add_one_eq_two,Rat.cast_ofNat] using l
  · simp only [hk,↓reduceIte] at hs hn ⊢
    obtain ⟨a,c,rfl⟩ := two_shape gs hn
    have l := two_bound hs.1 a c (hw _ (by simp)) (hw _ (by simp)) T.center T.delta hu (ha _ (by simp)) (ha _ (by simp))
    rw [← hs.2,mul_div_cancel_left₀ _ h0]
    simpa only [List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,List.length_cons,List.length_nil,zero_add,Nat.cast_one,div_one] using l

/-- The sole score inequality is the one supplied by the explicit formula,
before state comparison and before any residual charge. -/
def formula (b k : ℚ) (L : Law) : Prop :=
  (b:ℝ)*((T.entry:ℝ)-T.gain k L) ≤ (T.energy:ℝ)

theorem balance (b k p slope fee : ℚ) (gs : List Gram) (L : Law) (q : ℝ)
    (hb : 0 < b) (h0 : T.scale ≠ 0)
    (hs : T.hypothesis k L q) (hn : gs.length = if k = 2 then 4 else 2)
    (hw : ∀ g ∈ gs, ∀ r ∈ g, r.length = T.width)
    (hu : T.center.length = T.labels.length)
    (ha : ∀ g ∈ gs, (T.coeff g).length = T.labels.length)
    (hfee : fee = T.C/2*(T.units gs:ℚ)) (hd : slope = (T.delta:ℚ)/T.scale)
    (h : T.formula b k L) :
    ((b*(T.entry - (T.mean k gs + slope*p + fee)) - T.energy : ℚ):ℝ) +
    (b:ℝ)*slope*((p:ℝ)-q) ≤ 0 := by
  have a := (T.comparison k gs L q hs hn hw hu ha).resolve_right h0
  have eq : (T.delta:ℝ)*(q/T.scale) = slope*q := by rw [hd]; push_cast; ring
  rw [eq] at a
  have ef : (fee:ℝ) = (T.C:ℝ)/2*(T.units gs:ℝ) := by rw [hfee]; push_cast; rfl
  rw [← ef] at a
  have b0 : (0:ℝ) ≤ b := by exact_mod_cast hb.le
  unfold formula at h
  push_cast
  linarith only [h,mul_le_mul_of_nonneg_left a b0]

end Table
end
end PoissonMaster.EventMoments
