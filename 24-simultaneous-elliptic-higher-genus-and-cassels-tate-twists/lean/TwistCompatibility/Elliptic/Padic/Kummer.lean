import TwistCompatibility.Elliptic.Padic.SquareClasses
import TwistCompatibility.Genus2.Local.OddUnits

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

theorem dominates (hp : p ≠ 2) {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    cl (x-y) = cl x := by
  obtain ⟨u,hu,he⟩ := Genus2.Local.Edge.open_unit_square hp h
  have hx := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  rw [he,cl_mul hx (pow_ne_zero 2 hu),cl_square (pow_ne_zero 2 hu) (IsSquare.sq _),add_zero]

theorem small_left (hp : p ≠ 2) {x y : ℚ_[p]} (h : ‖x‖ < ‖y‖) :
    cl (x-y) = cl (-y) := by
  rw [show x-y = -y - -x by ring]
  exact dominates hp (by simpa using h)

theorem parity_zero {x : ℚ_[p]} (hx : ‖x‖ = 1) : (cl x).1 = 0 := by
  simp [cl,norm_one_val hx]

theorem mn : cl (-1 : ℚ_[p]) = (0,bit (-1 : ZMod p)) := by
  simpa using cl_unit (x := (-1 : ℤ_[p])) (by simp)

variable {h k x : ℚ_[p]} {a b c : Class}

structure Distinct (h k : ℚ_[p]) : Prop where
  left : h ≠ 0
  right : k ≠ 0
  apart : h ≠ k

def On (h k x y : ℚ_[p]) : Prop := y^2 = x * (x-h) * (x-k)

abbrev Point (h k : ℚ_[p]) := Option {P : ℚ_[p] × ℚ_[p] // On h k P.1 P.2}

def coords (h k x : ℚ_[p]) : Class × Class × Class :=
  (if x = 0 then cl (-h) + cl (-k) else cl x,
   if x = h then cl h + cl (h-k) else cl (x-h),
   if x = k then cl k + cl (k-h) else cl (x-k))

def kummerMap (h k : ℚ_[p]) : Point h k → Class × Class × Class
  | none => 0
  | some P => coords h k P.val.1

/-- The three implications let a single vanishing factor be recovered by norm one. -/
def At (h k x : ℚ_[p]) (a b c : Class) : Prop :=
  a+b+c = 0 ∧ (x ≠ 0 → a = cl x) ∧ (x ≠ h → b = cl (x-h)) ∧ (x ≠ k → c = cl (x-k))

def Hit (h k : ℚ_[p]) (a b c : Class) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 0) ∨ ∃ x, At h k x a b c

theorem trace_zero (m : Hit h k a b c) : a+b+c = 0 := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨_,m⟩
  · simp
  exact m.1

theorem zero_hit (h k : ℚ_[p]) : Hit h k 0 0 0 := Or.inl ⟨rfl,rfl,rfl⟩

theorem at_iff (hp : p ≠ 2) (s : Distinct h k) :
    At h k x a b c ↔ coords h k x = (a,b,c) ∧ ∃ y, On h k x y := by
  have h0 := s.left
  have k0 := s.right
  have hk := s.apart
  by_cases u : x = 0
  · subst x
    simp [At,coords,On,h0.symm,k0.symm,Prod.ext_iff]
    grind [twice]
  by_cases v : x = h
  · subst x
    simp [At,coords,On,h0,hk,Prod.ext_iff]
    grind [twice]
  by_cases w : x = k
  · subst x
    simp [At,coords,On,k0,hk.symm,Prod.ext_iff]
    grind [twice]
  simp only [At,coords,u,v,w,ne_eq,not_false_eq_true,true_implies,↓reduceIte,Prod.mk.injEq]
  constructor
  · rintro ⟨ht,rfl,rfl,rfl⟩
    refine ⟨by simp,?_⟩
    have hz := mul_ne_zero (mul_ne_zero u (sub_ne_zero.mpr v)) (sub_ne_zero.mpr w)
    have hq := (square_iff hp hz).mpr (by
      rw [cl_mul (mul_ne_zero u (sub_ne_zero.mpr v)) (sub_ne_zero.mpr w),
        cl_mul u (sub_ne_zero.mpr v),ht])
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hq
    exact ⟨y,hy.symm⟩
  · rintro ⟨⟨rfl,rfl,rfl⟩,y,hy⟩
    have hq := cl_square (mul_ne_zero (mul_ne_zero u (sub_ne_zero.mpr v)) (sub_ne_zero.mpr w))
      ((isSquare_iff_exists_sq _).mpr ⟨y,hy.symm⟩)
    rw [cl_mul (mul_ne_zero u (sub_ne_zero.mpr v)) (sub_ne_zero.mpr w),
      cl_mul u (sub_ne_zero.mpr v)] at hq
    exact ⟨hq,rfl,rfl,rfl⟩

theorem range_iff (hp : p ≠ 2) (s : Distinct h k) :
    (a,b,c) ∈ Set.range (kummerMap h k) ↔ Hit h k a b c := by
  constructor
  · rintro ⟨_|⟨⟨x,y⟩,he⟩,hz⟩
    · change ((0 : Class),0,0) = (a,b,c) at hz
      exact Or.inl (by simpa [eq_comm] using hz)
    · exact Or.inr ⟨x,(at_iff hp s).mpr ⟨hz,y,he⟩⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨x,hx⟩)
  · exact ⟨none,rfl⟩
  obtain ⟨hz,y,hy⟩ := (at_iff hp s).mp hx
  exact ⟨some ⟨(x,y),hy⟩,hz⟩

theorem norm_one (hp : p ≠ 2) (s : Distinct h k) (P : Point h k) :
    (kummerMap h k P).1 + (kummerMap h k P).2.1 + (kummerMap h k P).2.2 = 0 :=
  trace_zero ((range_iff hp s).mp ⟨P,rfl⟩)

theorem root_zero (h k : ℚ_[p]) :
    Hit h k (cl (-h) + cl (-k)) (cl (-h)) (cl (-k)) := by
  refine Or.inr ⟨0,?_,fun he => (he rfl).elim,by simp,by simp⟩
  rw [add_assoc,twice]

theorem root_left (h k : ℚ_[p]) :
    Hit h k (cl h) (cl h + cl (h-k)) (cl (h-k)) := by
  exact Or.inr ⟨h,by rw [add_assoc,add_assoc,twice,add_zero,twice],fun _ => rfl,fun he => (he rfl).elim,fun _ => rfl⟩

theorem root_right (h k : ℚ_[p]) :
    Hit h k (cl k) (cl (k-h)) (cl k + cl (k-h)) := by
  exact Or.inr ⟨k,by grind [twice],fun _ => rfl,fun _ => rfl,fun he => (he rfl).elim⟩

theorem swap_hit (m : Hit k h a c b) : Hit h k a b c := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,ht,u,v,w⟩
  · exact zero_hit _ _
  exact Or.inr ⟨x,by rwa [add_right_comm],u,w,v⟩

theorem shift_hit (m : Hit (-h) (k-h) b a c) : Hit h k a b c := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,ht,u,v,w⟩
  · exact zero_hit _ _
  refine Or.inr ⟨x+h,by rwa [add_comm a b],?_,?_,?_⟩
  · intro hn
    rw [← sub_neg_eq_add]
    exact v (fun e => hn (by rw [e,neg_add_cancel]))
  · intro hn
    rw [add_sub_cancel_right]
    exact u (fun e => hn (by rw [e,zero_add]))
  · intro hn
    rw [show x+h-k = x-(k-h) by ring]
    exact w (fun e => hn (by rw [e,sub_add_cancel]))

theorem at_unique (hp : p ≠ 2) (s : Distinct h k) {a' b' c' : Class}
    (m : At h k x a b c) (n : At h k x a' b' c') : (a,b,c) = (a',b',c') :=
  ((at_iff hp s).mp m).1.symm.trans ((at_iff hp s).mp n).1

end TwistCompatibility.Elliptic.Odd
