import TwistCompatibility.Genus2.PadicGeneral.Install
import TwistCompatibility.Elliptic.DyadicPadic.Table

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
local notation "𝔽" => ZMod 2
variable {r : Fin 5 → ℚ_[2]} {d x y : ℚ_[2]} {z : Fin 5 → Cl2}

open scoped Classical
abbrev Five := Fin 5 → Cl2

def rhs (r : Fin 5 → ℚ_[2]) (d x : ℚ_[2]) := d * ∏ i, (x - r i)

def Factors (r : Fin 5 → ℚ_[2]) (d x : ℚ_[2]) (z : Fin 5 → Cl2) : Prop :=
  (∑ i, z i) = 0 ∧ ∀ i, x ≠ r i → z i = cl2 d + cl2 (x - r i)

def rows (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) : Set (Fin 5 → Cl2) :=
  {z | ∃ x y, y^2 = rhs r d x ∧ Factors r d x z}

def image (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) := Submodule.span 𝔽 (rows r d)

def kummer (r : Fin 5 → ℚ_[2]) (d x : ℚ_[2]) (i : Fin 5) : Cl2 :=
  if x = r i then ∑ j ∈ Finset.univ.erase i, (cl2 d + cl2 (x - r j))
  else cl2 d + cl2 (x - r i)

theorem cl_product {ι : Type} (s : Finset ι) (f : ι → ℚ_[2]) (h : ∏ i ∈ s, f i ≠ 0) :
    cl2 (∏ i ∈ s, f i) = ∑ i ∈ s, cl2 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact cl_square one_ne_zero IsSquare.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at h ⊢
    rw [Finset.sum_insert hi, cl_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      ih (right_ne_zero_of_mul h)]

theorem rhs_class (h : rhs r d x ≠ 0) :
    cl2 (rhs r d x) = ∑ i, (cl2 d + cl2 (x - r i)) := by
  unfold rhs at h ⊢
  rw [cl_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), cl_product _ _ (right_ne_zero_of_mul h),
    Finset.sum_add_distrib]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, twice]

theorem away_roots (h : rhs r d x ≠ 0) (i : Fin 5) : x ≠ r i :=
  sub_ne_zero.mp ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) i (Finset.mem_univ _))

theorem lift (t : Factors r d x z) : ∃ y, y^2 = rhs r d x := by
  by_cases h : rhs r d x = 0
  · exact ⟨0,by rw [h]; ring⟩
  have he : cl2 (rhs r d x) = 0 := by
    rw [rhs_class h, ← t.1]
    exact Finset.sum_congr rfl fun i _ => (t.2 i (away_roots h i)).symm
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp ((square_iff h).mpr he)
  exact ⟨y,hy.symm⟩

theorem root_eq (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) (i : Fin 5) :
    (0 : ℚ_[2])^2 = rhs r d (r i) := by
  rw [rhs, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i)),mul_zero]
  norm_num

theorem factors (hr : Function.Injective r) (hd : d ≠ 0) (hy : y^2 = rhs r d x) :
    Factors r d x (kummer r d x) := by
  have h (i : Fin 5) (hi : x ≠ r i) : kummer r d x i = cl2 d + cl2 (x-r i) :=
    ite_eq_right hi
  refine ⟨?_, h⟩
  by_cases ht : ∃ i, x = r i
  · obtain ⟨i,rfl⟩ := ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have he : ∑ j ∈ Finset.univ.erase i, kummer r d (r i) j =
        ∑ j ∈ Finset.univ.erase i, (cl2 d + cl2 (r i-r j)) :=
      Finset.sum_congr rfl fun j hj => h j (hr.ne (Finset.mem_erase.mp hj).1.symm)
    rw [he,kummer,ite_eq_left rfl, twice]
  push Not at ht
  have hn : rhs r d x ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr
    fun i _ => sub_ne_zero.mpr (ht i))
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h i (ht i)),← rhs_class hn]
  exact cl_square hn (hy ▸ IsSquare.sq _)

theorem determined (hz : ∑ i, z i = 0) (i : Fin 5) :
    z i = ∑ j ∈ Finset.univ.erase i, z j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hz
  exact CharTwo.add_eq_zero.mp hz

theorem unique (hr : Function.Injective r) (t : Factors r d x z) : z = kummer r d x := by
  funext i
  unfold kummer
  split
  · rename_i hi
    rw [determined t.1 i]
    exact Finset.sum_congr rfl fun j hj => t.2 j
      (fun h => (Finset.mem_erase.mp hj).1 (hr (h.symm.trans hi)))
  exact t.2 i ‹_›

theorem root_mem (hr : Function.Injective r) (hd : d ≠ 0) (i : Fin 5) :
    kummer r d (r i) ∈ image r d :=
  Submodule.subset_span (show _ ∈ rows r d from
    ⟨r i,0,root_eq r d i,factors hr hd (root_eq r d i)⟩)

theorem rows_iff : z ∈ rows r d ↔ ∃ x, Factors r d x z := by
  constructor
  · rintro ⟨x,_,_,t⟩
    exact ⟨x,t⟩
  rintro ⟨x,t⟩
  obtain ⟨y,hy⟩ := lift t
  exact ⟨x,y,hy,t⟩


abbrev Point (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) :=
  Option {p : ℚ_[2] × ℚ_[2] // p.2 ^ 2 = rhs r d p.1}

def kummerMap (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) : Point r d → Five
  | none => 0
  | some p => kummer r d p.val.1

theorem norm_one (hr : Function.Injective r) (hd : d ≠ 0) (P : Point r d) :
    ∑ i, kummerMap r d P i = 0 := by
  cases P with
  | none => simp [kummerMap]
  | some p => exact (factors hr hd p.property).1

theorem range_iff (hr : Function.Injective r) (hd : d ≠ 0) :
    z ∈ Set.range (kummerMap r d) ↔ z = 0 ∨ z ∈ rows r d := by
  constructor
  · rintro ⟨_|p,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨_,_,p.property,factors hr hd p.property⟩
  rintro (rfl|⟨x,y,hy,hz⟩)
  · exact ⟨none,rfl⟩
  exact ⟨some ⟨(x,y),hy⟩,(unique hr hz).symm⟩

theorem trace_zero (hz : z ∈ image r d) : ∑ i, z i = 0 := by
  induction hz using Submodule.span_induction with
  | mem b hb => obtain ⟨_,_,_,h⟩ := hb; exact h.1
  | zero => simp
  | add b c _ _ h k => simp [Finset.sum_add_distrib,h,k]
  | smul t b _ h => simp [← Finset.smul_sum,h]

theorem centered_rhs (h d x : ℚ_[2]) :
    rhs (PadicGeneral.centered h) d x = d*x*(x^2 - 1)*(x^2 - h^2) := by
  simp [rhs,PadicGeneral.centered,Fin.prod_univ_succ]
  ring

end TwistCompatibility.Genus2.DyadicH
