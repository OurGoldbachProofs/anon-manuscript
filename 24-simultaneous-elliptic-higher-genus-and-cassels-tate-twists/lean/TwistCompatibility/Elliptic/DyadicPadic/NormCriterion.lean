import TwistCompatibility.Elliptic.DyadicPadic.Angular

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic

/-- Both summands are required to be nonzero. -/
def SplitOne (a b : Cl2) : Prop :=
  ∃ x y : ℚ_[2], x ≠ 0 ∧ y ≠ 0 ∧ x+y = 1 ∧ cl2 x = a ∧ cl2 y = b

def trial (i j : Fin 4) : Cl2 × Cl2 :=
  let n := i.val+1
  let u := 2*j.val+1
  ((n,bits u),(0,bits (1-2^n*(u:ZMod 8))))

theorem trial_one (i j : Fin 4) : SplitOne (trial i j).1 (trial i j).2 := by
  let n := i.val+1
  let u : ℤ := 2*(j.val : ℤ)+1
  let x : ℚ_[2] := ↑((2:ℤ)^n*u)
  let y : ℤ_[2] := 1-2^n*u
  have hu : Odd u := ⟨j.val,rfl⟩
  have hx : Rep n x u := rep_int n hu
  have h : red y = 1-2^n*(u:ZMod 8) := by
    rw [show y = 1-2^n*u from rfl,map_sub,map_one,map_mul,map_pow,map_ofNat,map_intCast]
  have hy : (red y).val%2 = 1 := by
    rw [h]
    exact (digit_test n (Nat.succ_pos _) _ (cast_odd hu)).1
  refine ⟨x,y,rep_ne hx,?_,?_,?_,?_⟩
  · exact norm_ne_zero_iff.mp (by rw [Odd.unit_norm (red_odd hy)]; exact one_ne_zero)
  · unfold x y
    rw [PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_intCast]
    push_cast
    change (2:ℚ_[2])^n*u + (1-2^n*u) = 1
    ring
  · apply code_inj
    rw [rep_digit hx]
    have he : ∀ z : ZMod 8, (bits z).1.val+2*(bits z).2.val = z.val/2 := by decide +kernel
    change Dyadic.digit n u = code (n,bits (↑(2*j.val+1)))
    have hh : (↑(2*j.val+1) : ZMod 8) = (u:ZMod 8) := by unfold u; push_cast; rfl
    rw [hh]
    simp only [code,he,val_cast,ZMod.val_natCast,Dyadic.digit]
  · rw [cl_unit hy,h]
    unfold u n trial
    push_cast
    rfl

theorem one_swap {a b : Cl2} (ht : SplitOne a b) : SplitOne b a := by
  obtain ⟨x,y,hx,hy,h,ha,hb⟩ := ht
  exact ⟨y,x,hy,hx,(add_comm _ _).trans h,hb,ha⟩

theorem one_inverse {a b : Cl2} (ht : SplitOne a b) : SplitOne a ((0,1,1)+b+a) := by
  obtain ⟨x,y,hx,hy,h,ha,hb⟩ := ht
  refine ⟨1/x,(-y)/x,div_ne_zero one_ne_zero hx,div_ne_zero (neg_ne_zero.mpr hy) hx,
    ?_,?_,?_⟩
  · rw [← add_div,div_eq_iff hx]
    linear_combination -h
  · rw [cl_div one_ne_zero hx,cl_square one_ne_zero IsSquare.one,zero_add,ha]
  rw [cl_div (neg_ne_zero.mpr hy) hx,cl_neg hy,hb,ha]

set_option maxHeartbeats 1200000 in
theorem cover (a b : Cl2) (h : hilbert2 a b = 0) :
    ∃ i j : Fin 4,
      let p := (trial i j).1
      let q := (trial i j).2
      (a,b) = (p,q) ∨ (a,b) = (q,p) ∨ (a,b) = (p,(0,1,1)+q+p) := by
  revert a b
  decide +kernel

theorem split_iff (a b : Cl2) : SplitOne a b ↔ hilbert2 a b = 0 := by
  constructor
  · rintro ⟨x,y,hx,hy,h,rfl,rfl⟩
    have ht : y = 1-x := by linear_combination h
    rw [ht]
    exact steinberg hx (fun he => hy (by rw [ht,he,sub_self]))
  intro h
  obtain ⟨i,j,he⟩ := cover a b h
  have hm := trial_one i j
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hm
  · exact one_swap hm
  exact one_inverse hm

theorem all_classes (a : Cl2) : ∃ x : ℚ_[2], x ≠ 0 ∧ cl2 x = a := by
  obtain ⟨x,_,hx,_,_,ha,_⟩ := (split_iff a 0).mpr (by simp [hilbert2])
  exact ⟨x,hx,ha⟩

/-- The Hilbert exponent vanishes exactly on norms from the quadratic algebra
with parameter x, including the split algebra when x is a square. -/
theorem norm_iff {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    hilbert2 (cl2 x) (cl2 y) = 0 ↔ ∃ a b : ℚ_[2], y = a^2-x*b^2 := by
  constructor
  · intro ht
    obtain ⟨z,w,hz,hw,h,h₁,h₂⟩ := (split_iff _ _).mpr ht
    obtain ⟨u,_,hu⟩ := (same_class hz hx).mp h₁
    obtain ⟨v,hv,hv'⟩ := (same_class hw hy).mp h₂
    refine ⟨1/v,u/v,?_⟩
    field_simp
    linear_combination h-hu-hv'
  rintro ⟨a,b,h⟩
  by_cases hb : b = 0
  · rw [hb] at h
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at h
    rw [cl_square hy ((isSquare_iff_exists_sq _).mpr ⟨a,h⟩)]
    simp [hilbert2]
  by_cases ha : a = 0
  · rw [ha] at h
    have he : y = (-x)*b^2 := by linear_combination h
    rw [he,cl_mul (neg_ne_zero.mpr hx) (pow_ne_zero 2 hb),
      cl_square (pow_ne_zero 2 hb) (IsSquare.sq _),add_zero,cl_neg hx]
    exact (by decide +kernel : ∀ t : Cl2, hilbert2 t ((0,1,1)+t) = 0) _
  apply (split_iff _ _).mp
  have hu := div_ne_zero hb ha
  have hv := div_ne_zero one_ne_zero ha
  refine ⟨x*(b/a)^2,y*(1/a)^2,mul_ne_zero hx (pow_ne_zero _ hu),
    mul_ne_zero hy (pow_ne_zero _ hv),?_,?_,?_⟩
  · field_simp
    linear_combination h
  · rw [cl_mul hx (pow_ne_zero 2 hu),cl_square (pow_ne_zero 2 hu) (IsSquare.sq _),add_zero]
  rw [cl_mul hy (pow_ne_zero 2 hv),cl_square (pow_ne_zero 2 hv) (IsSquare.sq _),add_zero]

end TwistCompatibility.Elliptic.DyadicPadic
