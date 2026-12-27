module
public import CongruentNumbersAndThetaLifting.TwistTorsion
public import CongruentNumbersAndThetaLifting.PrimaryDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open WeierstrassCurve.Affine
abbrev Tors (t d : ℚ) := AddCommGroup.torsion (curve t d).Point
variable {t d : ℚ}

theorem horizontal (hd : |d| < t) {x : ℚ} :
    (curve t d).Nonsingular x 0 ↔ x=0 ∨ x=t-d ∨ x=-(t+d) := by
  rw [nonsingular_iff,affine_eq,root_form]
  constructor
  · rintro ⟨h,_⟩
    simp only [zero_pow (by decide : 2 ≠ 0),eq_comm (a:= (0:ℚ)), mul_eq_zero] at h
    rcases h with (h|h)|h <;> first | left; linarith | right; left; linarith | right; right; linarith
  · have ht := (abs_nonneg _).trans_lt hd
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
    intro e
    constructor
    · rcases e with rfl|rfl|rfl <;> ring
    · left
      simp only [curve]
      rcases e with rfl|rfl|rfl <;>
        nlinarith [mul_pos ht (sub_pos.mpr h₂), mul_pos ht (show 0 < t+d by linarith),
          proper_area hd]

noncomputable def rootPoint (hd : |d| < t) (x : ℚ) (h : x=0 ∨ x=t-d ∨ x=-(t+d)) :
    Tors t d :=
  ⟨Point.some x 0 ((horizontal hd).mpr h), y_zero_finite _⟩

theorem klein_four (hd : |d| < t)
    (he : ∀ {x y : ℚ} (h : (curve t d).Nonsingular x y),
      IsOfFinAddOrder (Point.some x y h) → y=0) :
    Nonempty (Tors t d ≃+ (Fin 2 → ZMod 2)) := by
  let f : Fin 4 → Tors t d := ![0, rootPoint hd 0 (.inl rfl),
    rootPoint hd (t-d) (.inr (.inl rfl)),rootPoint hd (-(t+d)) (.inr (.inr rfl))]
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      have g := congrArg Subtype.val e
      have ht := (abs_nonneg _).trans_lt hd
      obtain ⟨ha,hb⟩ := abs_lt.mp hd
      fin_cases i <;> fin_cases j <;>
        first | rfl | (simp [f,rootPoint,Point.zero_def] at g; done) |
          (simp [f,rootPoint] at g; linarith)
    · rintro ⟨P,hP⟩
      cases P with
      | zero => exact ⟨0,rfl⟩
      | some x y h =>
        obtain rfl := he h hP
        rcases (horizontal hd).mp h with rfl|rfl|rfl
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
  have := Finite.of_surjective f hf.2
  apply elementary_group
  · rintro ⟨P,hP⟩
    apply Subtype.ext
    change (2:ℕ) • P = 0
    cases P with
    | zero => change (2:ℕ) • (0 : (curve t d).Point) = 0; simp
    | some x y h =>
      obtain rfl := he h hP
      rw [two_smul,y_zero_double]
  · rw [← Nat.card_eq_of_bijective f hf,Nat.card_fin]; decide

theorem right_group (ht : 0 < t) : Nonempty (Tors t 0 ≃+ (Fin 2 → ZMod 2)) :=
  klein_four (by simpa using ht) fun h => (right_torsion ht h).mp

theorem obtuse_group (ht : 0 < t) : Nonempty (Tors (2*t) (-t) ≃+ (Fin 2 → ZMod 2)) :=
  klein_four (by rw [abs_neg,abs_of_pos ht]; linarith) fun h => (obtuse_torsion ht h).mp

theorem acute_group {n : ℕ} (hn : Squarefree n) (hne : n ≠ 1) :
    Nonempty (Tors (2*n) n ≃+ (Fin 2 → ZMod 2)) := by
  have hp : 0 < (n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
  refine klein_four (by rw [abs_of_pos hp]; linarith) ?_
  intro x y h hf
  by_contra hy
  exact hne (acute_exceptions hn hp h hy hf).1

def cyclicMap {G : Type} [AddCommGroup G] {n : ℕ} [NeZero n] (P : G)
    (h : n • P = 0) : ZMod n →+ G where
  toFun i := i.val • P
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add, ← add_nsmul]
    have e := congrArg (fun k : ℕ => k • P) (Nat.mod_add_div (a.val+b.val) n)
    simpa [add_nsmul, mul_comm n, mul_smul, h] using e

theorem eight_structure {G : Type} [AddCommGroup G] [Finite G] (sizeG : Nat.card G ≤ 8)
    (P T : G) (hp : (4:ℕ) • P = 0) (ht : (2:ℕ) • T = 0)
    (np : (2:ℕ) • P ≠ 0) (nt : T ≠ 0) (diff : (2:ℕ) • P ≠ T) :
    Nonempty (G ≃+ (ZMod 2 × ZMod 4)) := by
  let f := (cyclicMap T ht).coprod (cyclicMap P hp)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b⟩ h
    change a.val • T + b.val • P = 0 at h
    have av := a.val_lt
    have bv := b.val_lt
    have h2 := congrArg (fun g : G => (2:ℕ) • g) h
    have ha : (2:ℕ) • (a.val • T) = 0 := by rw [smul_comm,ht,smul_zero]
    simp only [smul_add,ha,zero_add,smul_zero,← mul_smul] at h2
    have even : b.val=0 ∨ b.val=2 := by
      have cases : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 := by omega
      rcases cases with e|e|e|e
      · exact .inl e
      · rw [e,mul_one] at h2; contradiction
      · exact .inr e
      · rw [e,show 2*3 = (2:ℕ)+4 by decide,add_nsmul,hp,add_zero] at h2; contradiction
    rcases even with e|e
    · rw [e,zero_smul,add_zero] at h
      have a0 : a.val=0 := by
        by_contra h'
        rw [show a.val = 1 by omega,one_smul] at h
        contradiction
      exact Prod.ext ((ZMod.val_eq_zero _).mp a0) ((ZMod.val_eq_zero _).mp e)
    · rw [e] at h
      rcases (show a.val=0 ∨ a.val=1 by omega) with ha'|ha'
      · rw [ha',zero_smul,zero_add] at h; contradiction
      · rw [ha',one_smul] at h
        rw [two_smul] at ht
        exact (diff (add_left_cancel (h.trans ht.symm))).elim
  have lb := Nat.card_le_card_of_injective f inj
  have eq : Nat.card (ZMod 2 × ZMod 4) = Nat.card G := by
    apply le_antisymm lb
    rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod]; exact sizeG
  exact ⟨(AddEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩)).symm⟩

noncomputable def extra (x y : ℚ) (h : OnCubic 2 1 x y) (hy : y ≠ 0)
    (he : (x = -1 ∧ y^2 = 4) ∨ (x = 3 ∧ y^2 = 36)) : Tors 2 1 :=
  ⟨Point.some x y (regular h hy),by
    rw [AddCommGroup.mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨4,by decide,addOrderOf_dvd_iff_nsmul_eq_zero.mp (by
      rw [exact_order_four _ he])⟩⟩

theorem exceptional_group : Nonempty (Tors 2 1 ≃+ (ZMod 2 × ZMod 4)) := by
  have hd : |(1:ℚ)| < 2 := by norm_num
  let T := rootPoint hd 0 (.inl rfl)
  let P := extra 3 6 (by norm_num [OnCubic]) (by norm_num) (by norm_num)
  let f : Fin 8 → Tors 2 1 := ![0,T,
    rootPoint hd 1 (by norm_num),rootPoint hd (-3) (by norm_num),P,
    extra 3 (-6) (by norm_num [OnCubic]) (by norm_num) (by norm_num),
    extra (-1) 2 (by norm_num [OnCubic]) (by norm_num) (by norm_num),
    extra (-1) (-2) (by norm_num [OnCubic]) (by norm_num) (by norm_num)]
  have hs : Function.Surjective f := by
    rintro ⟨Q,hQ⟩
    cases Q with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      by_cases hy : y = 0
      · subst y
        have hz := (horizontal hd).mp h
        norm_num at hz
        rcases hz with rfl|rfl|rfl
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      have rule := @acute_exceptions x y 1 (by simp) (by norm_num)
      rw [Nat.cast_one,mul_one] at rule
      have exc := (rule h hy hQ).2
      rcases exc with ⟨rfl,he⟩|⟨rfl,he⟩
      · rcases eq_or_eq_neg_of_sq_eq_sq y 2 (by linarith) with rfl|rfl
        · exact ⟨6,rfl⟩
        · exact ⟨7,rfl⟩
      · rcases eq_or_eq_neg_of_sq_eq_sq y 6 (by linarith) with rfl|rfl
        · exact ⟨4,rfl⟩
        · exact ⟨5,rfl⟩
  have := Finite.of_surjective f hs
  have hP : addOrderOf P.val = 4 := exact_order_four _ (.inr ⟨rfl,by norm_num⟩)
  refine eight_structure (by simpa using Nat.card_le_card_of_surjective f hs) P T ?_ ?_ ?_ ?_ ?_
  · apply Subtype.ext
    change (4:ℕ) • P.val = 0
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,hP]
  · apply Subtype.ext
    change (2:ℕ) • T.val = 0
    rw [two_smul]
    exact y_zero_double _
  · intro e
    have a : (2:ℕ) • P.val = 0 := congrArg Subtype.val e
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,hP] at a
    norm_num at a
  · intro e
    exact Point.some_ne_zero _ (congrArg Subtype.val e : T.val = 0)
  · intro e
    have a : (2:ℕ) • P.val = T.val := congrArg Subtype.val e
    rw [two_smul] at a
    have g := congrArg (fun Q : (curve 2 1).Point => Q.xRep 0) a
    simp only [P,extra,doubling_x _ (by norm_num : (6:ℚ) ≠ 0),T,rootPoint,
      Point.xRep_some,Matrix.cons_val_zero] at g
    norm_num at g

#print axioms exceptional_group
#print axioms horizontal
#print axioms klein_four
#print axioms right_group
#print axioms obtuse_group
#print axioms acute_group
#print axioms eight_structure

end CongruentNumbersAndThetaLifting
