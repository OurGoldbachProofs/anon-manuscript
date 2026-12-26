import TwistCompatibility.Genus2.DyadicH.Rank

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open PadicGeneral (Separated centered)
local notation "𝔽" => ZMod 2
variable {h d x : ℚ_[2]} {z : Five}

def negClass : Cl2 := (0,1,1)

def atZero (D H : Cl2) : Five := ![D+H,D,0,D+negClass,D+negClass+H]

def origin (D : Cl2) : Five := ![D,D,0,D+negClass,D+negClass]

def mirror : Five →ₗ[𝔽] Five where
  toFun v := ![v 1+v 2, v 0+v 2, v 2, v 4+v 2, v 3+v 2]
  map_add' a b := by ext i <;> fin_cases i <;> simp <;> abel
  map_smul' c a := by ext i <;> fin_cases i <;> simp

theorem zero_factors (s : Separated h) (d : ℚ_[2]) :
    Factors (centered h) d 0 (atZero (cl2 d) (cl2 h)) := by
  constructor
  · simp [Fin.sum_univ_succ,atZero]
    ext <;> simp <;> grind
  intro i
  fin_cases i <;> simp [atZero,centered,cl_square one_ne_zero IsSquare.one,
    cl_neg s.nz,mn,negClass,add_assoc]

theorem origin_factors (s : Separated h) (hs : IsSquare h) (d : ℚ_[2]) :
    Factors (centered h) d 0 (origin (cl2 d)) := by
  simpa [atZero,origin,cl_square s.nz hs] using zero_factors s d

theorem origin_mem (s : Separated h) (hs : IsSquare h) (d : ℚ_[2]) :
    origin (cl2 d) ∈ image (centered h) d :=
  Submodule.subset_span (rows_iff.mpr ⟨_,origin_factors s hs d⟩)

theorem mirror_zero (D H : Cl2) : mirror (atZero (D+H) H) = atZero D H := by
  ext i <;> fin_cases i <;> simp [mirror,atZero] <;> grind

theorem mirror_trace (hz : ∑ i, z i = 0) : ∑ i, mirror z i = 0 := by
  simp [Fin.sum_univ_succ,mirror,fifth hz]
  ext <;> simp <;> grind

theorem mirror_project (hz : ∑ i, z i = 0) :
    project (mirror z) = Family.conjugate 3 (project z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [project,mirror,Family.conjugate,Family.τ,fifth hz] <;>
    grind

/-- The reciprocal map interchanges the two base points. Its translation is
the class of the Weierstrass point at the origin. -/
theorem reciprocal (s : Separated h) {e : ℚ_[2]} (he : cl2 e = cl2 d + cl2 h) (hx : x ≠ 0)
    (hf : Factors (centered h) e x z) :
    Factors (centered h) d (h/x) (mirror z + atZero (cl2 d) (cl2 h)) := by
  have hz : z 2 = cl2 d + cl2 h + cl2 x := by
    simpa [centered,he] using hf.2 2 (show x ≠ centered h 2 from hx)
  have h0 := hf.2 0
  have h1 := hf.2 1
  have h3 := hf.2 3
  have h4 := hf.2 4
  simp [centered,he] at h0 h1 h3 h4
  constructor
  · simp only [Pi.add_apply, Finset.sum_add_distrib,mirror_trace hf.1,(zero_factors s d).1,zero_add]
  intro i
  fin_cases i <;> simp [mirror,atZero,centered,hz,negClass]
  · intro ha
    have he : x ≠ -1 := fun e => ha (by rw [e,div_neg,div_one])
    have hn : x+1 ≠ 0 := by simpa using sub_ne_zero.mpr he
    rw [show h/x+h = h*(x+1)/x by field_simp; ring,cl_div (mul_ne_zero s.nz hn) hx,
      cl_mul s.nz hn,h1 he]
    ext <;> simp <;> grind
  · intro ha
    have he : x ≠ -h := fun e => ha (by rw [e,div_neg,div_self s.nz])
    have hn : x+h ≠ 0 := by simpa using sub_ne_zero.mpr he
    rw [show h/x+1 = (x+h)/x by field_simp; ring,cl_div hn hx,h0 he]
    ext <;> simp <;> grind
  · intros
    rw [cl_div s.nz hx,add_assoc]
  · intro ha
    have he : x ≠ h := fun e => ha (by rw [e,div_self s.nz])
    have hn := sub_ne_zero.mpr he
    rw [show h/x-1 = -(x-h)/x by field_simp; ring,cl_div (neg_ne_zero.mpr hn) hx,
      cl_neg hn,h4 he]
    ext <;> simp <;> grind
  intro ha
  have he : x ≠ 1 := fun e => ha (by rw [e,div_one])
  have hn := sub_ne_zero.mpr he
  rw [show h/x-h = -(h*(x-1))/x by field_simp; ring,
    cl_div (neg_ne_zero.mpr (mul_ne_zero s.nz hn)) hx,cl_neg (mul_ne_zero s.nz hn),
    cl_mul s.nz hn,h3 he]
  ext <;> simp <;> grind

theorem mirror_twist (s : Separated h) {e : ℚ_[2]} (he : cl2 e = cl2 d + cl2 h)
    (hz : z ∈ image (centered h) e) :
    mirror z ∈ image (centered h) d := by
  have h0 : atZero (cl2 d) (cl2 h) ∈ image (centered h) d :=
    Submodule.subset_span (rows_iff.mpr ⟨_,zero_factors s d⟩)
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hf⟩ := (rows_iff).mp hv
    by_cases hx : x = 0
    · subst x
      rw [(unique s.inj hf).trans (unique s.inj (zero_factors s e)).symm,he,mirror_zero]
      exact h0
    have ht := (rows_iff).mpr ⟨_,reciprocal s he hx hf⟩
    exact (image _ _).add_mem_iff_left h0 |>.mp (Submodule.subset_span ht)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul a v _ hv => rw [map_smul]; exact Submodule.smul_mem _ _ hv

theorem mirror_mem (s : Separated h) (hs : IsSquare h) (hz : z ∈ image (centered h) d) :
    mirror z ∈ image (centered h) d :=
  mirror_twist s (by rw [cl_square s.nz hs,add_zero]) hz

theorem stable (s : Separated h) (hs : IsSquare h) (d : ℚ_[2]) :
    ∀ v ∈ space (centered h) d, Family.conjugate 3 v ∈ space (centered h) d := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,mirror_mem s hs hz,mirror_project (trace_zero hz)⟩

end TwistCompatibility.Genus2.DyadicH
