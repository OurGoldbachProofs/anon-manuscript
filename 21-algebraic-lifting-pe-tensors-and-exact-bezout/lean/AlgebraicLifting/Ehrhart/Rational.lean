import AlgebraicLifting.Ehrhart.Translated
import AlgebraicLifting.Ehrhart.Assembly

/-! Full-dimensional rational polytopes: a polynomial on each congruence
class with denominator D.  Negative arguments use the class of the negative
integer, not the original residue. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial
variable {ι α : Type} [Fintype ι] {D : ℕ}

def residue (hD : 0 < D) (n : ℤ) : Fin D :=
  ⟨(n % D).toNat,by
    have := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hD : (0 : ℤ) < D)
    omega⟩

def offset (j : Fin D) := (j.val : ℝ) / D

theorem decompose (hD : 0 < D) (n : ℤ) :
    ((n / D : ℤ) : ℝ) + offset (residue hD n) = (n : ℝ) / D := by
  have hd : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.ediv_mul_add_emod n D)
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast] at he
  unfold offset residue
  dsimp
  rw [← Int.cast_natCast (n % D).toNat,Int.toNat_of_nonneg
    (Int.emod_nonneg n (Nat.cast_ne_zero.mpr hD.ne'))]
  field_simp
  linarith

variable [LinearOrder α] [Fintype α] {v : α → ι → ℤ} {q : Space ι}

theorem shifted_partition (hg : transverse (liftMap (embedZ ∘ v)) q)
    (k : ℤ) (δ : ℝ) (t : ℕ) (S : Set (ι → ℝ))
    (hS : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • S ↔
      ∃ c : LCells v, occupies c q ((k : ℝ) + δ,embedZ z)) :
    count S t = ∑ c : LCells v, Nat.card ((frameOf c).ShiftSlice (coords c q) δ k) := by
  let T := fun c : LCells v => (frameOf c).ShiftSlice (coords c q) δ k
  let _ : ∀ c, Finite (T c) := fun c => Finite.of_equiv _
    ((frameOf c).translated_split (hg.2 c) δ k).some
  have ht {y : Grid ι} (hy : y.1 = k) :
      castGrid y + (δ,0) = ((k : ℝ) + δ,embedZ y.2) :=
    Prod.ext (by change (y.1 : ℝ) + δ = _; rw [hy]) (add_zero _)
  let f : (Σ c, T c) → {z : ι → ℤ // embedZ z ∈ (t : ℝ) • S} := fun ⟨c,y⟩ =>
    ⟨y.val.2,(hS _).mpr ⟨c,by rw [← ht y.property.1]; exact y.property.2⟩⟩
  rw [← Nat.card_sigma (β := T)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨c,y⟩ ⟨d,z⟩ he
    have he' : y.val = z.val :=
      Prod.ext (y.property.1.trans z.property.1.symm) (congrArg Subtype.val he)
    have hcy : occupies c q (castGrid y.val + (δ,0)) := y.property.2
    rw [he'] at hcy
    have hcd := hcy.unique (d := d) z.property.2
    subst d
    rw [show y = z from Subtype.ext he']
  rintro ⟨z,hz⟩
  obtain ⟨c,hc⟩ := (hS _).mp hz
  exact ⟨⟨c,⟨(k,z),rfl,by
    change occupies c q (castGrid (k,z) + (δ,0))
    rw [ht rfl]
    exact hc⟩⟩,rfl⟩

def quasi (v : α → ι → ℤ) (q : Space ι) (j : Fin D) : ℝ[X] :=
  (∑ c : LCells v, (frameOf c).periodicPiece (coords c q) (offset j)).comp
    (C (D : ℝ)⁻¹ * X - C (offset j))

theorem quasi_degree (hD : 0 < D) (v : α → ι → ℤ) (q : Space ι) (j : Fin D) :
    (quasi v q j).natDegree ≤ Fintype.card ι := by
  have hn : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [quasi,natDegree_comp]
  refine (Nat.mul_le_mul ?_ ?_).trans (Nat.mul_one (Fintype.card ι)).le
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ => Frame.piece_degree _ _ _
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_C_mul_X _ (inv_ne_zero hn),natDegree_C]
  decide

theorem quasi_eval (hD : 0 < D) (v : α → ι → ℤ) (q : Space ι) (n : ℤ) :
    (quasi v q (residue hD n)).eval (n : ℝ) =
    ∑ c : LCells v, ((frameOf c).periodicPiece (coords c q) (offset (residue hD n))).eval
      ((n / D : ℤ) : ℝ) := by
  rw [quasi,eval_comp,eval_sub,eval_mul,eval_C,eval_C,eval_X,eval_finsetSum]
  rw [show (D : ℝ)⁻¹ * n - offset (residue hD n) = ((n / D : ℤ) : ℝ) by
    rw [mul_comm,← div_eq_mul_inv,← decompose hD n,add_sub_cancel_right]]

def IsQuasiEhrhart (hD : 0 < D) (S : Set (ι → ℝ)) (p : Fin D → ℝ[X]) : Prop :=
  (∀ j, (p j).natDegree ≤ Fintype.card ι) ∧
  (∀ t : ℕ, (p (residue hD t)).eval (t : ℝ) = count S t) ∧
  ∀ t : ℕ, 0 < t → (p (residue hD (-t))).eval (-(t : ℝ)) =
    (-1 : ℝ)^Fintype.card ι * count (interior S) t

theorem rational_range (hD : 0 < D) (v : α → ι → ℤ)
    (hi : (interior (convexHull ℝ (Set.range (embedZ ∘ v)))).Nonempty) :
    ∃ p : Fin D → ℝ[X], IsQuasiEhrhart hD
      ((D : ℝ)⁻¹ • convexHull ℝ (Set.range (embedZ ∘ v))) p := by
  let w := embedZ ∘ v
  let S := convexHull ℝ (Set.range w)
  let A := liftMap w
  obtain ⟨x,hx⟩ := hi
  have hn : (Set.range w).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,convexHull_empty,interior_empty] at hx
    exact hx
  have hC : (interior (cone A ∩ {y | 0 < y.1})).Nonempty := by
    rw [interior_inter]
    refine ⟨(1,x),(cone_open_slice w one_pos x).mpr (by rw [one_smul]; exact hx),?_⟩
    exact mem_interior_iff_mem_nhds.mpr ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < 1 from one_pos))
  obtain ⟨q,hq,hg⟩ := exists_transverse A hC
  rw [interior_inter] at hq
  have hp : 0 < q.1 := interior_subset hq.2
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine ⟨quasi v q,quasi_degree hD _ _,?_,?_⟩
  · intro t
    let k := (t : ℤ) / D
    let δ := offset (residue hD t)
    have he : (k : ℝ) + δ = (t : ℝ) / D :=
      (decompose hD t).trans (by rw [Int.cast_natCast])
    have ht : 0 ≤ (k : ℝ) + δ := he.symm ▸ div_nonneg (Nat.cast_nonneg _) hd.le
    have h : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • (D : ℝ)⁻¹ • S ↔
        ∃ c : LCells v, occupies c q ((k : ℝ) + δ,embedZ z) := by
      intro z
      rw [smul_smul,← div_eq_mul_inv,← he,← cone_slice w ht hn,closed_partition (compact_lifts w) hq.1 hg]
    rw [shifted_partition hg k δ t _ h,Nat.cast_sum,← Int.cast_natCast t,quasi_eval]
    apply sum_congr rfl
    intro c _
    apply (frameOf c).piece_eval (hg.2 c) ht
    right
    by_contra! hneg
    have hh : (∑ i, (frameOf c).coord q i) ≤ 0 := sum_nonpos fun i _ => hneg i
    rw [(frameOf c).height] at hh
    exact hp.not_ge hh
  intro t ht
  let k := -(t : ℤ) / D
  let δ := offset (residue hD (-t))
  have he : (k : ℝ) + δ = -((t : ℝ) / D) :=
    (decompose hD (-t)).trans (by rw [Int.cast_neg,Int.cast_natCast,neg_div])
  have ht' : (0 : ℝ) < (t : ℝ) / D := div_pos (Nat.cast_pos.mpr ht) hd
  have hk : (k : ℝ) + δ < 0 := he.trans_lt (neg_neg_of_pos ht')
  have he' : ((-k : ℤ) : ℝ) + -δ = (t : ℝ) / D := by rw [Int.cast_neg]; linarith
  have h : ∀ z : ι → ℤ, embedZ z ∈ (t : ℝ) • interior ((D : ℝ)⁻¹ • S) ↔
      ∃ c : LCells v, occupies c (-q) (((-k : ℤ) : ℝ) + -δ,embedZ z) := by
    intro z
    rw [interior_smul₀ (inv_ne_zero hd.ne'),smul_smul,← div_eq_mul_inv,he',
      ← cone_open_slice w ht',interior_partition (compact_lifts w) hq.1 hg]
  rw [shifted_partition hg.neg (-k) (-δ) t _ h,Nat.cast_sum,mul_sum,
    ← Int.cast_natCast t,← Int.cast_neg,quasi_eval]
  apply sum_congr rfl
  intro c _
  rw [map_neg]
  exact (frameOf c).piece_neg (hg.2 c) hk

omit [LinearOrder α] [Fintype α] in
theorem rational_ehrhart (hD : 0 < D) (V : Finset (ι → ℤ))
    (hi : (interior (convexHull ℝ (embedZ '' (V : Set (ι → ℤ))))).Nonempty) :
    ∃ p : Fin D → ℝ[X], IsQuasiEhrhart hD
      ((D : ℝ)⁻¹ • convexHull ℝ (embedZ '' (V : Set (ι → ℤ)))) p := by
  rw [Set.image_eq_range] at hi ⊢
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact rational_range hD (fun z : V => z.val) hi

/-- The sign in reciprocity is the dimension of the original affine span. -/
def IsRelativeQuasi (hD : 0 < D) (S : Set (ι → ℝ)) (m : ℕ) (p : Fin D → ℝ[X]) : Prop :=
  (∀ j, (p j).natDegree ≤ m) ∧
  (∀ t : ℕ, (p (residue hD t)).eval (t : ℝ) = count S t) ∧
  ∀ t : ℕ, 0 < t → (p (residue hD (-t))).eval (-(t : ℝ)) =
    (-1 : ℝ)^m * count (intrinsicInterior ℝ S) t

variable {a b : ℕ}

theorem residue_value (hD : 0 < D) (n : ℤ) : ((residue hD n).val : ℤ) = n % D :=
  Int.toNat_of_nonneg (Int.emod_nonneg n (Nat.cast_ne_zero.mpr hD.ne'))

def stretch (hb : 0 < b) (p : Fin b → ℝ[X]) (j : Fin (a*b)) : ℝ[X] :=
  if a ∣ j.val then
    (p (residue hb ((j.val : ℤ) / a))).comp (C (a : ℝ)⁻¹ * X)
  else 0

theorem stretch_applies (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    a ∣ (residue (Nat.mul_pos ha hb) n).val ↔ (a : ℤ) ∣ n := by
  rw [← Int.natCast_dvd_natCast,residue_value,Int.dvd_iff_emod_eq_zero,
    Int.emod_emod_of_dvd _ (by rw [Nat.cast_mul]; exact dvd_mul_right _ _),
    Int.dvd_iff_emod_eq_zero]

theorem stretch_eval (ha : 0 < a) (hb : 0 < b) (p : Fin b → ℝ[X]) (k : ℤ) :
    (stretch hb p (residue (Nat.mul_pos ha hb) (a*k))).eval ((a*k : ℤ) : ℝ) =
      (p (residue hb k)).eval (k : ℝ) := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have he : residue hb ((↑(residue (Nat.mul_pos ha hb) (a*k)).val : ℤ) / a) =
      residue hb k := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [residue_value,residue_value,residue_value,Nat.cast_mul,Int.mul_emod_mul_of_pos k _ ha',
      Int.mul_ediv_cancel_left _ ha'.ne',Int.emod_emod]
  rw [stretch,ite_eq_left ((stretch_applies ha hb _).mpr (dvd_mul_right _ _)),he,
    eval_comp,eval_mul,eval_C,eval_X,Int.cast_mul,Int.cast_natCast,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr ha.ne')]

theorem stretch_zero (ha : 0 < a) (hb : 0 < b) (p : Fin b → ℝ[X]) {n : ℤ} (hn : ¬(a : ℤ) ∣ n) :
    stretch hb p (residue (Nat.mul_pos ha hb) n) = 0 := by
  rw [stretch,ite_eq_right (mt (stretch_applies ha hb _).mp hn)]

omit [Fintype ι] in
theorem stretch_reciprocity {J : Type} [Fintype J] (ha : 0 < a) (hb : 0 < b)
    {S : Set (ι → ℝ)} {P : Set (J → ℝ)} {p : Fin b → ℝ[X]}
    (h : IsQuasiEhrhart hb P p)
    (hm : ∀ k, count S (a*k) = count P k ∧
      (0 < k → count (intrinsicInterior ℝ S) (a*k) = count (interior P) k))
    (hz : ∀ t, ¬ a ∣ t → count S t = 0 ∧ count (intrinsicInterior ℝ S) t = 0) :
    IsRelativeQuasi (Nat.mul_pos ha hb) S (Fintype.card J) (stretch hb p) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    unfold stretch
    split_ifs
    · rw [natDegree_comp,natDegree_C_mul_X _ (inv_ne_zero (Nat.cast_ne_zero.mpr ha.ne')),mul_one]
      exact h.1 _
    simp
  · intro t
    by_cases ht : a ∣ t
    · obtain ⟨k,rfl⟩ := ht
      rw [(hm k).1,← h.2.1 k]
      simpa only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast] using stretch_eval ha hb p k
    rw [stretch_zero ha hb p (mt Int.natCast_dvd_natCast.mp ht),eval_zero,(hz t ht).1,Nat.cast_zero]
  intro t ht
  by_cases h' : a ∣ t
  · obtain ⟨k,rfl⟩ := h'
    have hk : 0 < k := Nat.pos_of_mul_pos_left ht
    rw [(hm k).2 hk,← h.2.2 k hk]
    simpa only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_neg,mul_neg] using
      stretch_eval ha hb p (-k)
  rw [stretch_zero ha hb p (by simpa only [dvd_neg,Int.natCast_dvd_natCast] using h'),eval_zero,(hz t h').2,Nat.cast_zero,mul_zero]

/-- The possible heights of integral points on an affine slice form a subgroup. -/
def heights (D : ℕ) (A : AffineSubspace ℝ (ι → ℝ)) (x : ι → ℝ) : AddSubgroup ℤ where
  carrier := {n | ∃ z : ι → ℤ, embedZ z - ((n : ℝ) / D) • x ∈ A.direction}
  zero_mem' := ⟨0,by simp [show embedZ (0 : ι → ℤ) = 0 by ext; simp [embedGrid]]⟩
  add_mem' := by
    rintro n m ⟨z,hz⟩ ⟨w,hw⟩
    refine ⟨z+w,?_⟩
    rw [show embedZ (z+w) = embedZ z + embedZ w by ext; simp [embedGrid],Int.cast_add,add_div,add_smul,
      add_sub_add_comm]
    exact A.direction.add_mem hz hw
  neg_mem' := by
    rintro n ⟨z,hz⟩
    refine ⟨-z,?_⟩
    rw [show embedZ (-z) = -embedZ z by ext; simp [embedGrid],Int.cast_neg,neg_div,neg_smul,
      neg_sub_neg,← neg_sub]
    exact A.direction.neg_mem hz

omit [Fintype ι] in
theorem stride (hD : 0 < D) {A : AffineSubspace ℝ (ι → ℝ)} {x : ι → ℤ} (hx : embedZ x ∈ A) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ D = a*b ∧
      (∃ z : ι → ℤ, (b : ℝ) • embedZ z ∈ A) ∧
      ∀ n : ℕ, (n : ℤ) ∈ heights D A (embedZ x) → a ∣ n := by
  let H := heights D A (embedZ x)
  obtain ⟨r,hr⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  rw [show r • (1 : ℤ) = r by simp,← Int.zmultiples_natAbs r] at hr
  have iffH (n : ℕ) : (n : ℤ) ∈ H ↔ r.natAbs ∣ n := by
    rw [← hr,Int.mem_zmultiples_iff,Int.natCast_dvd_natCast]
  have hd : r.natAbs ∣ D := (iffH D).mp ⟨x,by
    rw [Int.cast_natCast,div_self (Nat.cast_ne_zero.mpr hD.ne'),one_smul,sub_self]
    exact Submodule.zero_mem _⟩
  obtain ⟨b,hb⟩ := hd
  have ha : 0 < r.natAbs := Nat.pos_of_mul_pos_right (hb ▸ hD)
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hD)
  obtain ⟨z,hz⟩ := (iffH _).mpr (dvd_refl _)
  refine ⟨_,b,ha,hb',hb,⟨z,?_⟩,fun n => (iffH n).mp⟩
  have h := A.direction.smul_mem (b : ℝ) hz
  rw [smul_sub,smul_smul,Int.cast_natCast,show (b : ℝ) * (r.natAbs / (D : ℝ)) = 1 by
    rw [hb,Nat.cast_mul]
    field_simp,one_smul] at h
  exact (sub_add_cancel _ _ : (b : ℝ) • embedZ z - embedZ x + embedZ x = _ ) ▸
    (show (b : ℝ) • embedZ z - embedZ x + embedZ x ∈ A from
      AffineSubspace.vadd_mem_of_mem_direction h hx)

theorem scaled_intrinsic {c : ℝ} (hc : c ≠ 0) (S : Set (ι → ℝ)) :
    intrinsicInterior ℝ (c • S) = c • intrinsicInterior ℝ S :=
  (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) c hc).toAffineEquiv.intrinsicInterior_image S

end AlgebraicLifting.Ehrhart
