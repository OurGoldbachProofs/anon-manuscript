import TwistCompatibility.Genus2.PadicGeneral.DivValues

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

/-- Reduced Mumford data. The polynomial v can be zero, including for degree-zero u. -/
def Reduced (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (u v : ℚ_[p][X]) : Prop :=
  u.Monic ∧ u.natDegree ≤ 2 ∧ v.degree < u.degree ∧ u ∣ v^2 - polynomial r d

def splitSpan (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :=
  Submodule.span 𝔽 {z | ∃ u v, Reduced r d u v ∧ u.Splits ∧ z = descent r d u}

def divisorSpan (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :=
  Submodule.span 𝔽 {z | ∃ u v, Reduced r d u v ∧ z = descent r d u}

theorem reduced_point (hy : y^2 = rhs r d x) :
    Reduced r d (X-C x) (C y) := by
  refine ⟨monic_X_sub_C _,by rw [natDegree_X_sub_C]; decide,?_,?_⟩
  · rw [degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le (by decide)
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,eval_C,eval_point,hy,sub_self]

theorem unit_data (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) : Reduced r d 1 0 :=
  ⟨monic_one,by simp,by simp,one_dvd _⟩

theorem unit_zero (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) : descent r d 1 = 0 := by
  funext i
  simp only [descent,regular,eval_one,one_ne_zero,↓reduceIte,natDegree_one,pow_zero,one_mul]
  exact cl_square one_ne_zero IsSquare.one

theorem split_mem (hr : Function.Injective r) (hd : d ≠ 0) (hu : u.Monic)
    (h : u ∣ v ^ 2 - polynomial r d) (hs : u.Splits) : descent r d u ∈ image r d := by
  induction u using (measure (fun g : ℚ_[p][X] => g.natDegree)).wf.induction with
  | h u ih =>
    by_cases h0 : u.natDegree = 0
    · have he := hu.coeff_natDegree
      rw [h0] at he
      rw [eq_C_of_natDegree_eq_zero h0,he,map_one,unit_zero]
      exact Submodule.zero_mem _
    have hp : u.degree ≠ 0 := by rwa [degree_eq_natDegree hu.ne_zero,Ne,Nat.cast_eq_zero]
    obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero hp
    have hy := is_root_of_dvd hx h
    rw [eval_point] at hy
    obtain ⟨w,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot u x from hx)
    have hm := monic_X_sub_C x
    have hw := hm.of_mul_monic_left hu
    have ht : w.natDegree < ((X-C x)*w).natDegree := by
      rw [hm.natDegree_mul hw,natDegree_X_sub_C]
      omega
    rw [descent_mul hr hd hm hw h,linear hr hd]
    refine Submodule.add_mem _ (Submodule.subset_span (show _ ∈ rows r d from
      ⟨x,_,hy,factors hr hd hy⟩)) ?_
    exact ih w ht hw ((dvd_mul_left _ _).trans h) (hs.of_dvd hu.ne_zero (dvd_mul_left _ _))

theorem split_image (hr : Function.Injective r) (hd : d ≠ 0) :
    splitSpan r d = image r d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,_,h,hs,rfl⟩
    exact split_mem hr hd h.1 h.2.2.2 hs
  apply Submodule.span_le.mpr
  rintro z ⟨x,y,hy,hz⟩
  apply Submodule.subset_span
  refine ⟨X-C x,C y,reduced_point hy,Splits.X_sub_C x,?_⟩
  rw [linear hr hd,unique hr hz]

theorem image_le (hr : Function.Injective r) (hd : d ≠ 0) :
    image r d ≤ divisorSpan r d := by
  rw [← split_image hr hd]
  apply Submodule.span_mono
  rintro z ⟨u,v,h,_,hz⟩
  exact ⟨u,v,h,hz⟩

end TwistCompatibility.Genus2.PadicGeneral.Mumford
