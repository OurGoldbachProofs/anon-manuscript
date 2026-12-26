import TwistCompatibility.Elliptic.DyadicPadic.SquareClasses
import TwistCompatibility.Elliptic.Padic.Kummer

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct Point On)
open scoped Classical

variable {h k x : ℚ_[2]} {a b c : Cl2}

def coords (h k x : ℚ_[2]) : Cl2 × Cl2 × Cl2 :=
  (if x = 0 then cl2 (-h) + cl2 (-k) else cl2 x,
   if x = h then cl2 h + cl2 (h-k) else cl2 (x-h),
   if x = k then cl2 k + cl2 (k-h) else cl2 (x-k))

def kummerMap2 (h k : ℚ_[2]) : Point h k → Cl2 × Cl2 × Cl2
  | none => 0
  | some P => coords h k P.val.1

/-- The three implications let a single vanishing factor be recovered by norm one. -/
def At (h k x : ℚ_[2]) (a b c : Cl2) : Prop :=
  a+b+c = 0 ∧ (x ≠ 0 → a = cl2 x) ∧ (x ≠ h → b = cl2 (x-h)) ∧ (x ≠ k → c = cl2 (x-k))

def Hit (h k : ℚ_[2]) (a b c : Cl2) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 0) ∨ ∃ x, At h k x a b c

theorem trace_zero (m : Hit h k a b c) : a+b+c = 0 := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨_,m⟩
  · simp
  exact m.1

theorem zero_hit (h k : ℚ_[2]) : Hit h k 0 0 0 := Or.inl ⟨rfl,rfl,rfl⟩

theorem at_iff (s : Distinct h k) :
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
    have hq := (square_iff hz).mpr (by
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

theorem range_iff (s : Distinct h k) :
    (a,b,c) ∈ Set.range (kummerMap2 h k) ↔ Hit h k a b c := by
  constructor
  · rintro ⟨_|⟨⟨x,y⟩,he⟩,hz⟩
    · change ((0 : Cl2),0,0) = (a,b,c) at hz
      exact Or.inl (by simpa [eq_comm] using hz)
    · exact Or.inr ⟨x,(at_iff s).mpr ⟨hz,y,he⟩⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨x,hx⟩)
  · exact ⟨none,rfl⟩
  obtain ⟨hz,y,hy⟩ := (at_iff s).mp hx
  exact ⟨some ⟨(x,y),hy⟩,hz⟩

theorem norm_one (s : Distinct h k) (P : Point h k) :
    (kummerMap2 h k P).1 + (kummerMap2 h k P).2.1 + (kummerMap2 h k P).2.2 = 0 :=
  trace_zero ((range_iff s).mp ⟨P,rfl⟩)

theorem root_zero (h k : ℚ_[2]) :
    Hit h k (cl2 (-h) + cl2 (-k)) (cl2 (-h)) (cl2 (-k)) := by
  refine Or.inr ⟨0,?_,fun he => (he rfl).elim,by simp,by simp⟩
  rw [add_assoc,twice]

theorem root_left (h k : ℚ_[2]) :
    Hit h k (cl2 h) (cl2 h + cl2 (h-k)) (cl2 (h-k)) := by
  exact Or.inr ⟨h,by rw [add_assoc,add_assoc,twice,add_zero,twice],fun _ => rfl,fun he => (he rfl).elim,fun _ => rfl⟩

theorem root_right (h k : ℚ_[2]) :
    Hit h k (cl2 k) (cl2 (k-h)) (cl2 k + cl2 (k-h)) := by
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

theorem at_unique (s : Distinct h k) {a' b' c' : Cl2}
    (m : At h k x a b c) (n : At h k x a' b' c') : (a,b,c) = (a',b',c') :=
  ((at_iff s).mp m).1.symm.trans ((at_iff s).mp n).1

end TwistCompatibility.Elliptic.DyadicPadic
