import AffineShiftedStrip.BinaryFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Binary
noncomputable section
open Polynomial Finset Kloosterman


theorem residueMul (d h x y : ℕ) (hy : y < 2^d) :
    residue h (mul d h x y) = residue h x * residue h y := by
  have he := AdjoinRoot.mk_eq_mk.mpr (multiplyCorrect d h x y hy)
  rw [map_mul] at he
  exact he

theorem residueAdd (h x y : ℕ) :
    residue h (x ^^^ y) = residue h x + residue h y := by
  rw [residue,decodeXor,map_add];rfl

def sign (d x : ℕ) : ℂ := if 2^(d-1) ≤ x then -1 else 1

theorem signAdd (d x y : ℕ) (hd : 0 < d) (hx : x < 2^d) (hy : y < 2^d) :
    sign d (x ^^^ y) = sign d x * sign d y := by
  have hs (i : ℕ) (hi : i < 2^d) : sign d i = if i.testBit (d-1) then -1 else 1 := by
    rw [bitRule _ _ (by rwa [Nat.sub_add_cancel hd])]
    simp [sign]
  rw [hs _ (Nat.xor_lt_two_pow hx hy),hs x hx,hs y hy,Nat.testBit_xor]
  cases x.testBit (d-1) <;> cases y.testBit (d-1) <;> simp

theorem sumOfSigns (l : List ℕ) (f : ℕ → ℕ) (d : ℕ) :
    (l.map fun x => sign d (f x)).sum =
    (l.length : ℂ) - 2*(l.countP fun x => 2^(d-1) ≤ f x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.countP_cons]
    by_cases ha : 2^(d-1) ≤ f a <;> simp [sign,ha] <;> ring

namespace Model
variable {d h : ℕ} (A : Model d h)

def index (a : Model d h) (x : QuotRing h) : ℕ :=
  Classical.choose (a.surjective x)

theorem indexSpec (x : QuotRing h) :
    A.index x < 2^d ∧ residue h (A.index x) = x := Classical.choose_spec (A.surjective x)

theorem indexResidue (i : ℕ) (hi : i < 2^d) :
    A.index (residue h i) = i :=
  A.injective _ _ (A.indexSpec _).1 hi (A.indexSpec _).2

def addChar (a : Model d h) : AddChar (QuotRing h) ℂ where
  toFun := fun x => sign d (a.index x)
  map_zero_eq_one' := by
    rw [← show residue h 0 = 0 by simp [residue,decodeZero],
      a.indexResidue _ (by positivity)]
    simp [sign]
  map_add_eq_mul' := by
    intro x y
    have hx := (a.indexSpec x).1
    have hy := (a.indexSpec y).1
    have hxy : a.index (x+y) = a.index x ^^^ a.index y := by
      apply a.injective _ _ (a.indexSpec _).1 (Nat.xor_lt_two_pow hx hy)
      rw [(a.indexSpec _).2,residueAdd,(a.indexSpec x).2,(a.indexSpec y).2]
    rw [hxy,signAdd d _ _ a.hd hx hy]

theorem charResidue (i : ℕ) (hi : i < 2^d) :
    A.addChar (residue h i) = sign d i := by
  change sign d (A.index (residue h i)) = _
  rw [A.indexResidue _ hi]

theorem primitive : A.addChar.IsPrimitive := by
  intro x hx hχ
  obtain ⟨u,rfl⟩ := A.fieldUnit x hx
  have hd := A.hd
  have hi : 2^(d-1) < 2^d := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh := DFunLike.congr_fun hχ (↑(u⁻¹) * residue h (2^(d-1)))
  rw [AddChar.mulShift_apply,← mul_assoc,u.mul_inv,one_mul,A.charResidue _ hi] at hh
  change sign d (2^(d-1)) = 1 at hh
  norm_num [sign] at hh

variable [Fintype (QuotRing h)] [DecidableEq (QuotRing h)]
include A

theorem klExact (a b : ℕ) (ha : a < 2^d) (hb : b < 2^d) :
    kl A.addChar (residue h a) (residue h b) = (sumKl d h a b : ℂ) := by
  let f := fun x => mul d h a x ^^^ mul d h b (inverse d h x)
  have hnd : (units d h).Nodup := by
    apply List.Nodup.filter
    rw [nonzero,residues,List.drop_one,List.tail_range]
    exact List.nodup_range'
  have hs : kl A.addChar (residue h a) (residue h b) =
      ∑ x ∈ (units d h).toFinset, sign d (f x) := by
    symm
    let u := fun x (hx : x ∈ (units d h).toFinset) => Units.mkOfMulEqOne _ _
      (A.unitOfIndex x ((A.unitList x).mp (List.mem_toFinset.mp hx)))
    refine sum_bij u (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x hx y hy hxy
      exact A.injective _ _ ((A.unitList x).mp (List.mem_toFinset.mp hx)).2
        ((A.unitList y).mp (List.mem_toFinset.mp hy)).2 (congrArg Units.val hxy)
    · intro v _
      obtain ⟨i,hi,he⟩ := A.surjective ↑v
      have hn : i ≠ 0 := by
        intro h₀
        have he' := v.inv_mul
        rw [← he,h₀,show residue h 0 = 0 by simp [residue,decodeZero],mul_zero] at he'
        have hd := A.hd
        have hn := ((A.nz 1 (by exact one_lt_pow₀ (by decide) hd.ne')).mpr (by decide))
        simp [residue,decodeOne] at hn
        exact hn he'.symm
      exact ⟨i,List.mem_toFinset.mpr ((A.unitList i).mpr ⟨hn,hi⟩),Units.ext he⟩
    · intro x hx
      have h₁ := List.mem_toFinset.mp hx
      have h₂ := ((A.unitList x).mp h₁).2
      have h₃ := ((nonzeroMem _ _).mp (inverseSpec d h x h₁).1).2
      have hf : f x < 2^d := Nat.xor_lt_two_pow
        (mulBound _ _ _ _ A.bounds.1 A.bounds.2 ha)
        (mulBound _ _ _ _ A.bounds.1 A.bounds.2 hb)
      rw [← A.charResidue _ hf]
      unfold f
      rw [residueAdd,residueMul d h a x h₂,residueMul d h b _ h₃]
      rfl
  rw [hs,List.sum_toFinset _ hnd,sumOfSigns]
  simp only [sumKl,f,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat]

theorem normalized (x y : QuotRing h) (hxy : x ≠ 0 ∨ y ≠ 0) :
    kl A.addChar x y = kl A.addChar 1 (x*y) := by
  rcases hxy with hx|hy
  · obtain ⟨u,rfl⟩ := A.fieldUnit x hx
    have hh := scaling A.addChar (↑u) y u⁻¹
    rwa [inv_inv,u.mul_inv,mul_comm y,eq_comm] at hh
  · obtain ⟨v,rfl⟩ := A.fieldUnit y hy
    have hh := scaling A.addChar (↑v) x v⁻¹
    rw [inv_inv,v.mul_inv] at hh
    rw [hh]
    unfold kl
    rw [← Equiv.sum_comp (Equiv.inv (QuotRing h)ˣ)]
    simp [add_comm]

end Model

theorem foldBound (l : List ℕ) (s : ℕ) :
    s ≤ l.foldl Nat.max s ∧ (∀ n ∈ l, n ≤ l.foldl Nat.max s) ∧
    (l.foldl Nat.max s = s ∨ l.foldl Nat.max s ∈ l) := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ht,hb,he⟩ := ih (Nat.max s x)
    simp only [List.foldl_cons,List.mem_cons]
    constructor
    · exact (le_max_left _ _).trans ht
    constructor
    · intro n hn
      rcases hn with rfl | hn
      · exact (le_max_right _ _).trans ht
      exact hb _ hn
    rcases he with he|he
    · rcases le_total s x with h | h
      · exact Or.inr (Or.inl (he.trans (max_eq_right h)))
      exact Or.inl (he.trans (max_eq_left h))
    exact Or.inr (Or.inr he)

theorem maximumAttained (d h : ℕ) :
    (∀ i < 2^d, (sumKl d h 1 i).natAbs ≤ maximum d h) ∧
    (∃ i < 2^d, (sumKl d h 1 i).natAbs = maximum d h) := by
  have hf := foldBound ((residues d).map fun b => (sumKl d h 1 b).natAbs) 0
  have ht : ∀ i < 2^d, (sumKl d h 1 i).natAbs ≤ maximum d h := fun i hi =>
    hf.2.1 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  refine ⟨ht,?_⟩
  rcases hf.2.2 with h₁|h₂
  · have hh : maximum d h = 0 := h₁
    exact ⟨0,by positivity,le_antisymm (ht 0 (by positivity)) (by rw [hh];omega)⟩
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h₂
  exact ⟨i,List.mem_range.mp hi,he⟩

namespace Model
variable {d h : ℕ} (A : Model d h)
section
variable [Fintype (QuotRing h)] [DecidableEq (QuotRing h)]

def values (a : Model d h) : Set ℝ :=
  {t | ∃ x y : QuotRing h, (x ≠ 0 ∨ y ≠ 0) ∧ t = ‖kl a.addChar x y‖}

theorem normIndex (i : ℕ) (hi : i < 2^d) :
    ‖kl A.addChar 1 (residue h i)‖ = (sumKl d h 1 i).natAbs := by
  have he := A.klExact 1 i (one_lt_pow₀ (by decide) A.hd.ne') hi
  rw [show residue h 1 = 1 by simp [residue,decodeOne]] at he
  rw [he,Complex.norm_intCast]
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem maximumKl : IsGreatest A.values (maximum d h : ℝ) := by
  have h₁ : (1 : QuotRing h) ≠ 0 := by
    have hh := (A.nz 1 (one_lt_pow₀ (by decide) A.hd.ne')).mpr (by decide)
    simpa [residue,decodeOne] using hh
  obtain ⟨hb,i,hi,hi'⟩ := maximumAttained d h
  constructor
  · exact ⟨1,residue h i,Or.inl h₁,by rw [A.normIndex i hi,hi']⟩
  rintro _ ⟨x,y,hxy,rfl⟩
  obtain ⟨j,hj,hj'⟩ := A.surjective (x*y)
  rw [A.normalized x y hxy,← hj',A.normIndex _ hj]
  exact_mod_cast hb j hj

end

def tabulated : ℕ → ℕ
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | _ => 11

include A in
theorem maximumEntry (hd : d ≤ 5) : maximum d h = tabulated d := by
  have hp := A.hp
  have hd' := A.hd
  have he : ∀ (i : ℕ) (m : ℕ), h ∈ primes i →
      ((primes i).map (maximum i)).all (· == m) → maximum i h = m := by
    intro i m hh ht
    have hx := List.all_eq_true.mp ht _ (List.mem_map.mpr ⟨h,hh,rfl⟩)
    exact beq_iff_eq.mp hx
  interval_cases d <;> apply he _ _ hp
  · rw [fieldTwo.2];rfl
  · rw [fieldFour.2];rfl
  · rw [fieldEight.2];rfl
  · rw [fieldSixteen.2];rfl
  · rw [fieldThirtyTwo.2];rfl

theorem smallFieldMaximum [Fintype (QuotRing h)] [DecidableEq (QuotRing h)] (hd : d ≤ 5) :
    IsGreatest A.values (tabulated d : ℝ) := by
  rw [← A.maximumEntry hd]
  exact A.maximumKl

end Model
end
end AffineShiftedStrip.Binary
